function verifyLeftNativeContracts(){
 const H=eval(load("n2_HSource")),G=eval(load("n2_GSource")),B=load("n2_Blobs");
 const raw=id=>B[id].text,json=id=>JSON.parse(raw(id)),eq=(x,y)=>JSON.stringify(H.canon(x))===JSON.stringify(H.canon(y));
 const C=load("lnp_custody").value,p=load("lnp_packet").value,A=load("lnp_api").value,P=load("lnp_plan").value,F=load("lnp_frozen_plan").value,I=load("lnp_inverse").value,D=load("lnp_CheckoutDescriptor"),S=load("lnp_FrozenFiles"),old=load("lnp_BaselineFrozenPlan").value;
 const checks=[],check=(id,pass,evidence={})=>checks.push({id,result:pass?"PASS":"FAIL",evidence});
 const freeze=json("1cf3970017369dbfbaa28544e1ef343c7ecd4adf"),admission=json("b3ca65715a3434d5ec2b8abf83158319585b6acd"),stage=json("9d987277ac4de595c756e78644f8802e20231959"),proof=P.proof;
 check("admission:exact-root-status",admission.status==="ROOT_ACTUAL_SOURCE_ADMITTED_FOR_FIRST_NATIVE_GATE_UNCOMPILED"&&admission.new_accepted_modules===0&&admission.new_accepted_endpoints===0);
 for(const field of ["source_commit","source_tree"])check("source-freeze:"+field,freeze[field]===proof[field]&&admission.actual_source[field==="source_commit"?"commit":"tree"]===proof[field]);
 check("source-freeze:bundle",eq(freeze.bundle,{path:"left_seam_heads_crop623_source.bundle",sha256:proof.source_bundle.sha256,bytes:proof.source_bundle.bytes})&&admission.actual_source.bundle.git_blob===I.runtime_source_aliases[0].pin.git_blob);
 check("source-freeze:plan",freeze.source_plan.path===proof.plan_path&&freeze.source_plan.sha256===proof.plan_sha256&&freeze.source_plan.bytes===proof.plan_bytes&&freeze.source_input_plan_sha256===proof.plan_sha256);
 check("source-freeze:input",eq(freeze.actual_input,P.accepted_input)&&eq(F.native_input,P.accepted_input)&&eq(stage.native_input,P.accepted_input));
 check("source-freeze:scope",freeze.target_count===3&&freeze.printed_endpoints===11&&freeze.required_project_dependencies===100&&freeze.proof_modules===3&&freeze.literal_modules===0&&freeze.all_new_targets_uncompiled===true);
 check("source-freeze:zero-proof",freeze.compiler_invocations===0&&freeze.checker_invocations===0&&freeze.new_acceptance_claimed===false);
 check("source-freeze:source-bundle-only",admission.actual_source.local_bundle_only_commit===true&&admission.actual_source.remote_get_forbidden===true);
 check("source-freeze:actual-staging",G.textPin(raw("9d987277ac4de595c756e78644f8802e20231959")).sha256===freeze.staging_review_sha256&&G.textPin(raw("86ec49e0c8a655a58e3d9b0c8a5803ca033189ed")).sha256===freeze.changed_files_sha256);
 check("source-freeze:539-obligations",S.entries.length===539&&Object.keys(F.modules).length+F.evidence.length+F.support_files.length===539&&S.count===539);
 const current=new Map([...F.evidence,...F.support_files,...Object.values(F.modules)].map(x=>[x.path,x])),prior=new Map([...old.evidence,...old.support_files,...Object.values(old.modules)].map(x=>[x.path,x])),writes=new Map(stage.writes.map(x=>[x.path,x]));
 check("source-freeze:unique-paths",current.size===539&&new Set(S.entries.map(x=>x.path)).size===539);
 for(const x of S.entries){
  const f=current.get(x.path),a=prior.get(x.path),b=writes.get(x.path),same=(q)=>!!q&&q.sha256===x.sha256&&q.bytes===x.bytes;
  check("source-obligation:"+x.path,!!f&&same(f)&&(x.git_blob===null||/^[0-9a-f]{40}$/.test(x.git_blob))&&Number.isInteger(x.bytes)&&x.bytes>=0&&x.match_executed_baseline===same(a)&&x.match_actual_stage_write===same(b)&&(same(a)||same(b)),{binding:x});
 }
 for(let n=0;n<465;n++)check("original-evidence-dictionary:"+n,eq(F.evidence[n],old.evidence[n]),{descriptor:F.evidence[n]});
 for(let n=0;n<21;n++)check("original-support-dictionary:"+n,eq(F.support_files[n],old.support_files[n]),{descriptor:F.support_files[n]});
 const currentPaths=new Set(S.entries.map(x=>x.path));
 for(const [role,pathKey,hashKey] of [["gate","runner_path","runner_sha256"],["validator","intake_path","intake_sha256"],["utility","utility_path","utility_sha256"]]){
  const pin=I.helper_whole_identity.find(x=>x.role===role).current;
  check("frozen-selected-control:"+role,F[hashKey]===pin.sha256&&proof[{gate:"controller_sha256",validator:"intake_sha256",utility:"utility_sha256"}[role]]===pin.sha256);
  check("frozen-control-path:"+role,currentPaths.has(F[pathKey])||role==="gate"||role==="utility",{path:F[pathKey],separately_gate_pinned:role!=="validator"});
 }
 for(const x of I.helper_whole_identity)check("helper-identity:"+x.role,eq(x.current,x.baseline)&&x.whole_byte_identical===true&&G.textPin(raw(x.current.git_blob)).sha256===x.current.sha256);
 const helperFor={gate:A.proof_gate.gate,utility:A.proof_gate.utility,current_validator:A.proof_gate.validator};
 for(const [label,pin]of Object.entries(helperFor))for(const x of A.existing_supplier_API[label]){
  const txt=raw(pin.git_blob),slice=txt.slice(x.start_utf16,x.end_utf16);
  check("supplier-span:"+label+":"+x.name,slice===x.text&&eq(G.textPin(slice),x.pin)&&slice.startsWith("def "+x.name+"("),{pin:x.pin,start:x.start_utf16,end:x.end_utf16});
 }
 const gate=raw(A.proof_gate.gate.git_blob),utility=raw(A.proof_gate.utility.git_blob),wrap=load("lnp_wrapper").text,wf=load("lnp_workflow").text;
 check("gate:only-plan-driven-utility-call",eq([...gate.matchAll(/(?<![.A-Za-z0-9_])util\.([A-Za-z_]\w*)\(/g)].map(x=>x[1]),["run_targets"]));
 const requiredGate=[
  'assert counts == plan["target_counts"]',
  'assert item["module"] == name and name not in ready',
  'assert not target.exists() and not intake.file_at(payload, binding["object"]).exists()',
  'assert intake.imports(source) == item["imports"]',
  'assert all(dep in ready for dep in item["imports"] if dep.startswith("P196."))',
  'assert target["source_sha256"] != plan["modules"][name]["sha256"]',
  'assert len(modules) == contract["pairs"] == plan["scope"]["reused_pairs"]',
  'assert sha(input_directory / "modules.json") == contract["modules_sha256"]',
  'assert sha(helper_path) == plan["intake_sha256"]',
  'assert plan["scope"]["graph_query"] is False',
  'assert sha(source) == item["sha256"] and source.stat().st_size == item["bytes"]',
  'util.run_targets(config, out, payload, compiler, checker, env, receipt, record, generated, check_inputs)'
 ];
 for(const [j,t]of requiredGate.entries())check("gate:required-statement:"+j,gate.includes(t),{statement:t});
 const neededUtility=[
  "assert completed == c['target_order'][:index]",
  "assert all(record['targets'][previous]['status'] == 'passed' for previous in completed)",
  "['-j1', '-DwarningAsError=true']",
  "target['build_axioms'] = audit_axioms",
  "'official-same-object-replay-'",
  "'audit-imported-endpoints-'",
  "target['axioms'] == target['build_axioms']",
  "record['blocked_targets'] = c['target_order'][index + 1:]",
  "resource.setrlimit(resource.RLIMIT_CPU, (1200, 1200))",
  "resource.setrlimit(resource.RLIMIT_AS, (8 * 1024**3, 8 * 1024**3))",
  "wall=1210"
 ];
 neededUtility.forEach((t,j)=>check("utility:required-statement:"+j,t==="['-j1', '-DwarningAsError=true']"?utility.includes("'-j1', '-DwarningAsError=true'"):utility.includes(t),{statement:t}));
 check("wrapper:fixedschema",wrap.includes('assert p["schema"] == "'+P.schema+'"'));
 check("wrapper:fixedtargets",wrap.includes("TARGET_ORDER = "+JSON.stringify(proof.target_order,null,4))||(()=>{const a=wrap.indexOf("TARGET_ORDER = "),e=wrap.indexOf("\n]",a);return eq(JSON.parse(wrap.slice(a+15,e+2)),proof.target_order);})());
 check("wrapper:input-contract",wrap.includes('p["accepted_input"] == CROP_INPUT')&&wrap.includes('== 623'));
 const wfStatements=[
  "branches: ["+p.branch+"]",
  "github.ref == 'refs/heads/"+p.branch+"'",
  "cancel-in-progress: false",
  "assert os.environ['GITHUB_RUN_ATTEMPT']=='1'",
  "assert hashlib.sha256(raw).hexdigest()==os.environ['WRAPPER_PLAN_SHA256']",
  "if not __debug__: raise RuntimeError('Python optimization is not permitted')",
  "assert plan['wrapper']['sha256']=='"+p.selected_controls.wrapper.sha256+"'",
  "assert plan['wrapper']['bytes']==21692",
  "if: always() && steps.restore.outcome == 'success' && steps.gate.outcome != 'skipped'",
  "original_package_still_required",
  'test "$GATE_OUTCOME" = success',
  'test "$PACKAGE_OUTCOME" = success',
  'test "$ARCHIVE_OUTCOME" = success',
  'test "$RECEIPT_OUTCOME" = success',
  "['status']=='VERIFIED_NEW_GATE_RETAINED'"
 ];
 wfStatements.forEach((t,j)=>check("workflow:contract:"+j,wf.includes(t),{statement:t}));
 const timeouts=[...wf.matchAll(/^\s+timeout-minutes: (\d+)\s*$/gm)].map(x=>+x[1]);
 check("workflow:exact-timeouts",timeouts[0]===360&&timeouts.slice(1).reduce((a,b)=>a+b,0)===359,{timeouts});
 const requiredFiles=[P.wrapper,...Object.values(P.helpers),P.proof.source_bundle,P.intake_transport.parts_manifest,P.intake_transport.inventory,P.intake_transport.delta_parts_manifest,P.intake_transport.original_delta_pack_receipt];
 const checkout=new Map(D.paths.map(x=>[x.path,x]));
 for(const d of requiredFiles){const x=checkout.get(d.path);check("runtime-descriptor:"+d.path,!!x&&((x.pin&&x.pin.sha256===d.sha256&&x.pin.bytes===d.bytes)||(!x.pin&&B[x.sha]&&G.textPin(B[x.sha].text).sha256===d.sha256&&G.textPin(B[x.sha].text).bytes===d.bytes))&&Object.keys(d).sort().join(",")==="bytes,path,sha256",{descriptor:d,binding:x||null});}
 const baseParts=json("231a61d6fe8ad07bba05bbd83032af0114ffaf2a"),deltaParts=json("b973a1c9a81039bede1c61b9f8d8890fcc9f7d4b");
 check("parts:base13",baseParts.parts.length===13&&baseParts.parts.reduce((a,x)=>a+x.bytes,0)===P.intake_transport.archive.bytes&&baseParts.archive_sha256===P.intake_transport.archive.sha256);
 check("parts:delta57",deltaParts.parts.length===57&&deltaParts.parts.reduce((a,x)=>a+x.bytes,0)===P.intake_transport.delta_archive.bytes&&deltaParts.original_member_sha256===P.intake_transport.delta_archive.sha256&&deltaParts.inner_archive_expanded===false&&deltaParts.recompression===false);
 for(const x of baseParts.parts){const path="research/ci/e8_hosted_native6_wrapper_v1/assets/intake243_parts/"+x.path,y=checkout.get(path);check("base-part-metadata:"+x.index,!!y&&y.bytes===x.bytes&&/^[0-9a-f]{40}$/.test(y.sha)&&D.generated_before_common[0].parts.git_blob==="231a61d6fe8ad07bba05bbd83032af0114ffaf2a",{descriptor:x});}
 for(const [i,x]of deltaParts.parts.entries()){const y=checkout.get(x.path);check("delta-part-metadata:"+i,!!y&&y.sha===x.git_blob_sha&&y.pin?.sha256===x.sha256&&y.pin.bytes===x.bytes&&x.offset===deltaParts.parts.slice(0,i).reduce((a,z)=>a+z.bytes,0),{descriptor:x});}
 check("source-freeze:historical-dispatch-qualified",F.scope.native_consumer_dispatch_source_closed===false&&F.scope.native_consumer_dispatch_required_after_actual_source_freeze===true&&P.scope.dispatch.branch===p.branch&&P.scope.dispatch.workflow===p.workflow&&P.scope.dispatch.activation_owner==="ROOT");
 return{schema:"e8-left-seam-heads-native01-independent-source-runtime-contract-checks-v1",subject:C.subject,checks,check_count:checks.length,failures:checks.filter(x=>x.result!=="PASS"),actions:{runtime_helpers_invoked:0,original_acquisitions:0,opaque_body_reads:0,local_source_gets:0,ref_actions:0}};
}
