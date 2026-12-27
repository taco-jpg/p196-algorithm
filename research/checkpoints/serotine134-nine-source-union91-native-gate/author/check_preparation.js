function checkPreparation(input, hash, normalizeTargets) {
  const checks=[];
  const equal=(a,b)=>JSON.stringify(order(a))===JSON.stringify(order(b));
  function order(x){return Array.isArray(x)?x.map(order):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,order(x[k])])):x;}
  function check(name,pass,detail){checks.push({name,pass,...(detail?{detail}:{})});}
  const f=input.files, root=JSON.parse(input.root_inputs), intake=JSON.parse(input.carrier_intake);
  const union=JSON.parse(f["PROVIDER_UNION.json"]), project=JSON.parse(f["PROJECT_CLOSURE.json"]),scope=JSON.parse(f["scope.json"]);
  const manifest=JSON.parse(f["CARRIER85_MANIFEST.json"]), inventory=JSON.parse(f["CARRIER85_INVENTORY.json"]);
  const native=JSON.parse(f["CARRIER85_NATIVE_ACCEPTANCES.json"]), coverage=JSON.parse(f["original-foundation-acceptance.json"]);
  const receiving=JSON.parse(f["RECEIVING_BINDING.json"]), descriptor=JSON.parse(f["RECEIVED_1912.json"]);
  const plan=JSON.parse(f["RECEIVER_EXPECTED_PLAN.json"]), expectedNative=JSON.parse(f["NATIVE_1912_EXPECTED.json"]);
  const controller=f["prepare_nine_union91_gate.py"], restorer=f["restore_union91.py"],workflow=f["research-serotine134-nine-source-union91.yml.txt"];
  const refs=[...root.targets.map(t=>({id:t.id,...t.genuine_review})),...input.last_two_genuine_refs];
  const normalizedInput={prefix:input.prefix,modules:scope.targets.map(t=>t.module),provider_order:union.order,strict_flags_unchanged:controller.includes('FLAGS=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]'),items:scope.targets.map((t,i)=>({id:refs[i].id,source:f["sources/"+t.module.split(".").at(-1)+".lean.txt"],audit:f["sources/ImportedAudit"+(i+1)+".lean.txt"],review:f[t.original_source_review.local_file],review_origin:refs[i]}))};
  const normalized=normalizeTargets(normalizedInput,hash);
  checks.push(...normalized.checks);
  check("all complete target descriptors",equal(normalized.targets,scope.targets));
  check("all literal full-type inventory",equal(normalized.inventory,JSON.parse(f["FULL_TYPE_INVENTORY.json"]).modules));
  for(const ref of refs){const t=scope.targets.find(t=>t.original_source_review.commit===ref.commit&&t.original_source_review.path===ref.path);check("complete genuine pin "+ref.id,!!t&&equal(hash(f[t.original_source_review.local_file]),{bytes:ref.bytes,sha256:ref.sha256,git_blob:ref.git_blob}));}
  check("scope inactive and unbound",scope.status==="PREPARED_INACTIVE"&&scope.source_commit===null&&scope.activation_base===null&&scope.root_control_review===null&&scope.independent_control_review===null);
  check("fixed counts",scope.new_module_count===9&&scope.new_endpoint_count===9&&scope.new_native_stages===27&&scope.old_module_count===91&&scope.provider_union_count===91&&scope.legacy_module_count===6&&scope.legacy_graft_count===111);
  check("source API only",scope.source_api_review==="SOURCE_API_PASS_NATIVE_PENDING"&&scope.target_sources_unchanged===true);
  check("zero accepted operations",["old_builds","old_replays","new_tool_builds","new_trace_files","new_ledger_entries"].every(k=>scope[k]===0)&&scope.canonical_verifier_invoked===false);
  check("91 unique providers",union.provider_count===91&&union.providers.length===91&&new Set(union.providers.map(x=>x.module)).size===91);
  check("exact prior provider order",equal(union.order,root.prior_union.restore_closure.order));
  check("legacy six identity",equal(union.legacy_modules,input.legacy_modules)&&union.legacy_module_count===6&&union.legacy_graft_count===111);
  check("85 plus five plus one",union.providers.filter(x=>x.restoration==="carrier85").length===85&&union.providers.filter(x=>x.restoration==="old6").length===5&&union.providers.filter(x=>x.restoration==="received1912").length===1);
  const oldRows=new Map(root.prior_union.complete_restore_rows.map(x=>[x.module,x])), accepted=new Map(coverage.coverage.map(x=>[x.module,x]));
  const seen=new Set();
  for(const row of union.providers){
    const old=oldRows.get(row.module);
    check("provider imports "+row.module,equal(row.imports,old.direct_imports)&&row.imports.every(d=>d==="Std"||seen.has(d)));
    if(row.restoration!=="received1912")check("provider complete pins "+row.module,equal(row.source,old.source)&&equal(row.object,old.object)&&row.accepted_key===(old.acceptance.accepted_key??null)&&row.acceptance_kind===old.acceptance.kind);
    if(row.restoration==="carrier85"){
      for(const role of ["source","object"])check("carrier selected inventory "+row.module+":"+role,equal(inventory[row[role].member],{bytes:row[role].bytes,sha256:row[role].sha256}));
      if(row.acceptance_kind==="EXISTING_ACCEPTED_KERNEL_KEY"){
        const a=accepted.get(row.module);
        check("existing key "+row.module,!!a&&a.accepted_kernel_key===row.accepted_key);
        for(const [role,ext]of [["source",".lean"],["object",".olean"]]){
          const matches=a.files.filter(x=>x.path==="lean/"+row.module.replaceAll(".","/")+ext);
          check("existing accepted file "+row.module+":"+role,matches.length===1&&equal({bytes:matches[0].bytes,sha256:matches[0].sha256},{bytes:row[role].bytes,sha256:row[role].sha256}));
        }
      }
    }
    seen.add(row.module);
  }
  check("83 existing keys only",union.providers.filter(x=>x.restoration==="carrier85"&&x.acceptance_kind==="EXISTING_ACCEPTED_KERNEL_KEY").length===83);
  check("coverage untouched",hash(f["original-foundation-acceptance.json"]).sha256==="ec4449b761cf8185e8218460f5f99657c95d47f28fab7ebf5fa791b387bd69cd");
  check("whole 605 inventory literal",equal(inventory,intake.whole_original_archive_inventory)&&Object.keys(inventory).length===605&&Object.values(inventory).reduce((s,x)=>s+x.bytes,0)===105944620);
  check("whole archive exact pin",manifest.bytes===30703875&&manifest.sha256==="b6ed8f7f9ac6766186b436d9ae6362ed3282622fde9e394d4dafcb79327deea5");
  check("archive caps",manifest.max_part_bytes===4194304&&manifest.max_decompressed_bytes===134217728&&manifest.max_member_bytes===13922984&&manifest.max_selected_bytes===67108864&&manifest.max_archive_entries===4096);
  check("eight exact metadata parts",manifest.parts.length===8&&manifest.parts.every((p,i)=>equal(p,{index:i,offset:intake.original_archive_parts_manifest.parts[i].offset,commit:"65c04074009dfc15152cc169b9ed002d34653964",path:intake.original_archive_parts_manifest.parts[i].path,bytes:intake.original_archive_parts_manifest.parts[i].bytes,sha256:intake.original_archive_parts_manifest.parts[i].sha256,git_blob:intake.original_archive_parts_manifest.parts[i].blob_sha})));
  for(const part of manifest.parts){const entry=input.carrier_directory_tree.tree.find(x=>x.path===part.path.split("/").at(-1));check("actual carrier Git part "+part.index,!!entry&&entry.sha===part.git_blob&&entry.size===part.bytes);}
  check("two original native records",native.records.length===2&&new Set(native.records.map(x=>x.module)).size===2);
  for(const item of native.records){
    const row=union.providers.find(x=>x.module===item.module),r=item.record;
    check("accepted original record "+item.module,r.status==="passed"&&r.same_object_preserved===true&&r.accepted_dependency_rebuilds===0&&r.accepted_dependency_replays===0&&r.canonical_accepted_module_key===null&&r.target_lake_trace===null);
    check("accepted native source/object "+item.module,["source","object"].every(k=>equal({bytes:r[k].bytes,sha256:r[k].sha256},{bytes:row[k].bytes,sha256:row[k].sha256})));
    check("accepted record exact inventory "+item.module,equal(inventory[item.member],{bytes:item.pin.bytes,sha256:item.pin.sha256}));
    check("six original stage bodies "+item.module,Object.keys(r.actual_stage_receipts).length===6&&Object.entries(r.actual_stage_receipts).every(([path,pin])=>equal(inventory[item.stage_prefix+path],pin)));
  }
  const grafts=JSON.parse(f["ORIGINAL_GIT_BINDINGS.json"]).grafts;
  check("legacy graft manifest unchanged",hash(f["ORIGINAL_GIT_BINDINGS.json"]).sha256==="ea6ff6280645930542796ea416620560aaecc27d6448c05063f9af44c338020f");
  check("111 actual graft entries",grafts.length===111&&input.graft_metadata.length===111);
  for(const g of grafts){const match=input.graft_metadata.find(x=>x.path===g.path);check("legacy actual Git "+g.path,!!match&&match.entry.sha===g.git_blob&&match.entry.size===g.bytes);}
  check("new received descriptor actual pin",equal(hash(f["RECEIVED_1912.json"]),{bytes:9084,sha256:"67f86f3857004c8e2920686e701e5900414af43bc2b9026c7cb9aca5aeb903ba",git_blob:"815d6311a13405585c34812db66d25e14e903829"}));
  check("received descriptor origin",receiving.descriptor_origin.commit==="ab9d6a58828c190e293a13adaf4f1e0177b4bc03"&&receiving.ready===true&&receiving.status==="VERIFIED_BOUND_ROOT_RECEIVING");
  check("actual Root receipt result",descriptor.status==="VERIFIED"&&descriptor.received_original_requests===1&&descriptor.accepted_proof_processes===0&&descriptor.native_processes===0&&descriptor.ref_mutations===0&&descriptor.canonical_key===null);
  check("original native acceptance literal",equal(expectedNative,root.native_1912_binding)&&equal(descriptor.accepted_record,expectedNative.accepted_record)&&equal(plan.accepted_record,descriptor.accepted_record));
  check("original acquisition identity",equal(descriptor.original,plan.original)&&equal(descriptor.original_terminal,plan.terminal));
  check("source object audit direct pins",["source","audit"].every(role=>equal(descriptor[role],plan[role]))&&equal({bytes:descriptor.object.bytes,sha256:descriptor.object.sha256},plan.object));
  check("ten exact member roles",Object.keys(descriptor.carrier.members).length===10&&descriptor.carrier.commit==="f7f2ca9890dabb8d9ad4d63efa19548c1f27f82e"&&descriptor.carrier.tree==="97161aa77e43c18957e0545722faf8458d7db6e9");
  check("received binding exact paths",equal(receiving.source_origin,descriptor.carrier.members.source)&&equal(receiving.object_origin,descriptor.carrier.members.object));
  const receivedRow=union.providers.find(x=>x.restoration==="received1912");
  check("received row exact original pins",receivedRow.module===descriptor.module&&receivedRow.source.sha256===descriptor.source.sha256&&receivedRow.object.sha256===descriptor.object.sha256&&receivedRow.accepted_key===null);
  const projectExpected=union.providers.map(x=>Object.fromEntries(["module","imports","source","object","restoration","accepted_key","acceptance_kind"].map(k=>[k,x[k]])));
  check("whole project provider rows",equal(project.old_modules,projectExpected)&&equal(project.project_order,[...union.order,...scope.targets.map(t=>t.module)]));
  check("whole project new rows",equal(project.new_modules,scope.targets.map(t=>({module:t.module,imports:t.imports,endpoints:t.endpoints})))&&project.unselected_dependencies.length===0);
  const targetHash=hash(JSON.stringify(order(scope.targets))).sha256;
  check("target descriptor constant",controller.includes('TARGET_DESCRIPTOR_SHA="'+targetHash+'"'));
  const pinMap=JSON.parse(controller.match(/INPUT_PINS=(\{[\s\S]*?\n\})/)[1]);
  check("fifteen current input pins",Object.keys(pinMap).length===15);
  for(const[name,pin]of Object.entries(pinMap))check("controller input "+name,equal({bytes:hash(f[name]).bytes,sha256:hash(f[name]).sha256},pin));
  const split=t=>{const m=[...t.matchAll(/^(?:def|class) (\w+)/gm)];return Object.fromEntries(m.map((x,i)=>[x[1],t.slice(x.index,m[i+1]?.index??t.length)]));};
  const oldCode=split(input.baseline_controller),newCode=split(controller);
  const changed=Object.keys(oldCode).filter(k=>oldCode[k]!==newCode[k]);
  check("only six changed old callables",equal(changed,["load_scope","bind_control_review","preflight","prepare","NativeGate","collect"]));
  check("twenty complete callable identities",Object.keys(oldCode).filter(k=>oldCode[k]===newCode[k]).length===20);
  check("one union loader added",equal(Object.keys(newCode).filter(k=>!(k in oldCode)),["union_module"]));
  const stage=t=>t.slice(t.indexOf("    def stage("),t.indexOf("    def execute("));
  check("entire strict stage implementation unchanged",stage(newCode.NativeGate)===stage(oldCode.NativeGate));
  check("strict flags unchanged",normalizedInput.strict_flags_unchanged);
  check("root plus independent mandatory",controller.includes('control_reviews=[("root",scope["root_control_review"]),("independent",scope["independent_control_review"])]')&&controller.includes("assert len(reviewers)==len(set(reviewers))==2"));
  check("armed execution requires actual identity",controller.includes('scope["status"]=="FROZEN"')&&controller.includes('is_hex(scope["activation_base"],40) and is_hex(scope["source_commit"],40)'));
  check("all nine audits collected",controller.includes('for index in range(1,len(scope["targets"])+1):'));
  check("91 checked around stages",newCode.NativeGate.includes('len(self.bound["dependencies"])==91')&&newCode.NativeGate.includes('for entry in self.bound["dependencies"].values():'));
  check("unchanged runtime-only provider",hash(f["original_provider.py"]).sha256==="ccf101a85fa9d5cf8c6998bf1e7264b1f71960c26d5dd7002eaf5db2f05baa59");
  check("unchanged old6 member restorer",hash(f["restore_original_members.py"]).sha256==="0230b8cbcabacc3a98a1040479c1431e27819394ec5eba196de1579b646f9e95");
  check("Git-only union transport",!restorer.includes("api.github.com")&&!restorer.includes("/artifacts/")&&!restorer.includes("requests.")&&!restorer.includes("urlopen")&&!restorer.includes("lean4checker -"));
  check("read-only provider files",restorer.includes("path.chmod(0o444)")&&restorer.includes("source.chmod(0o444)")&&restorer.includes("obj.chmod(0o444)"));
  check("bounded exact whole archive",restorer.includes('observed == set(inventory)')&&restorer.includes('total == manifest["expected_regular_file_bytes"]')&&restorer.includes('member.isfile() and not member.issparse()')&&restorer.includes('entries <= 4096'));
  check("retained runtime marker schema",controller.includes("R95_HEAD117_STAGE ")&&controller.includes("R95_HEAD117_MODULE_ACCEPTED ")&&controller.includes("R95_HEAD117_BUNDLE "));
  check("workflow shallow checkout",workflow.includes("fetch-depth: 2")&&!workflow.includes("fetch-depth: 0"));
  check("workflow verifies syntax first",workflow.indexOf("python3 -m py_compile")<workflow.indexOf(" preflight "));
  check("strict execution budget retained",workflow.includes("ulimit -v 8388608")&&workflow.includes("ulimit -t 1200")&&workflow.includes('taskset -c "$R95_CPU" timeout --signal=TERM --kill-after=10s 1200'));
  check("inactive workflow outside active path",input.workflow_path===".github/workflows/research-serotine134-nine-source-union91.yml"&&!Object.keys(f).some(x=>x.startsWith(".github/")));
  check("no original acquisition/proof action by author",Object.values(input.operations).every(x=>x===0));
  return {schema:"p196-r134-nine-source-union91-author-checks-v1",status:checks.every(x=>x.pass)?"SOURCE_PREPARATION_PASS_UNEXECUTED":"SOURCE_PREPARATION_FAILED",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,python_syntax_checked:false,python_executed:false,native_executed:false,accepted_proof_processes:0,activation_authorized:false,original196_status:"UNDECIDED"};
}
