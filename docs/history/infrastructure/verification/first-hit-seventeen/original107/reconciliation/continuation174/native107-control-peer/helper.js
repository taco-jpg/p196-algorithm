{
  "schema": "p196.native107.independent-control-helper.v1",
  "function": "function review107(input,H){\n const {packet:p,prior106:o,qualified:q,sources,basisRow,claim,claimReceipt,delta,draftWorkflow}=input;\n const rows=[];const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);\n const check=(label,ok,detail)=>rows.push({label,pass:!!ok,...(detail===undefined?{}:{detail})});\n const role=(x,r)=>x.current_controls.find(c=>c.role===r);\n const cfg=p.configuration,act=p.activation,dir=\"research/checkpoints/2fda-native-symbolic/checkpoint162_hosted107\",wp=\".github/workflows/2fda-checkpoint162-native.yml\";\n check(\"configuration complete raw identity\",eq(H(JSON.stringify(cfg,null,2)+\"\\n\"),p.configuration_pin));\n check(\"activation complete raw identity\",eq(H(JSON.stringify(act,null,2)+\"\\n\"),p.activation_pin));\n check(\"prepared status\",p.status===\"PREPARED_NOT_ACTIVATED\");\n check(\"exact counts\",eq(cfg.counts,{parents:1,targets:2,exports:5}));\n check(\"actual list counts\",cfg.parents.length===1&&cfg.targets.length===2&&cfg.targets.reduce((s,t)=>s+t.endpoints.length,0)===5);\n check(\"activation counts\",eq(act.counts,cfg.counts));\n check(\"zero entry operation\",act.current_operation_native_entries_before_activation===0&&cfg.operation_boundary.source_native_entries===0);\n check(\"prior packet binding\",eq(p.prior_controls.packet,input.prior106Pin));\n check(\"expected current main workflow\",eq(act.expected_prior_workflow,role(o,\"Workflow\").pin));\n for(const r of [\"Driver\",\"Dedup\",\"RuntimeBootstrap\"]){\n  check(r+\" raw unchanged\",role(p,r).raw===role(o,r).raw);\n  check(r+\" identity unchanged\",eq(role(p,r).pin,role(o,r).pin));\n }\n for(const c of p.current_controls)check(\"control exact \"+c.role,eq(H(c.raw),c.pin));\n check(\"policy unchanged\",eq(cfg.policy,o.configuration.policy));\n check(\"runtime artifact unchanged\",eq(cfg.runtime_artifact,o.configuration.runtime_artifact));\n check(\"no literal audit substitution\",Object.keys(cfg.literal_type_audit_allowlist).length===0);\n const before=role(o,\"Preflight\").raw.split(\"\\n\"),after=role(p,\"Preflight\").raw.split(\"\\n\");\n const changes=before.map((x,i)=>x===after[i]?null:{line:i+1,before:x,after:after[i]}).filter(Boolean);\n check(\"six preflight label/count lines only\",before.length===after.length&&eq(changes.map(x=>x.line),[2,15,29,30,50,52]));\n const exp=role(o,\"Preflight\").raw.replaceAll(\"original106\",\"original107\").replaceAll(\"native106\",\"native107\")\n .replaceAll(\"2fda-native107-head18-eight-root-and-same-history-repairs\",\"2fda-native107-independent-i15-e2-scalars\")\n .replace('{\"parents\":140,\"targets\":18,\"exports\":33}','{\"parents\":1,\"targets\":2,\"exports\":5}')\n .replace('len(cfg[\"parents\"])==140 and len(cfg[\"targets\"])==18','len(cfg[\"parents\"])==1 and len(cfg[\"targets\"])==2')\n .replace('\"accepted_provider_count\":140','\"accepted_provider_count\":1')\n .replace('\"targets\":18,\"accepted_parents\":140','\"targets\":2,\"accepted_parents\":1');\n check(\"preflight exact allowed substitution\",exp===role(p,\"Preflight\").raw);\n check(\"exporter labels only\",role(o,\"Exporter\").raw.replaceAll(\"106\",\"107\")===role(p,\"Exporter\").raw);\n const wf=role(p,\"Workflow\").raw,oldwf=role(o,\"Workflow\").raw;\n check(\"sparse forward exact\",draftWorkflow.replace(delta.old_block,delta.new_block)===wf);\n check(\"sparse reverse exact\",wf.replace(delta.new_block,delta.old_block)===draftWorkflow);\n check(\"sparse unique block\",wf.split(delta.new_block).length===2&&draftWorkflow.split(delta.old_block).length===2);\n check(\"sparse noncone exact patterns\",wf.includes(\"sparse-checkout-cone-mode: false\\n          sparse-checkout: |\\n            /\"+wp+\"\\n            /\"+dir+\"/\\n\"));\n check(\"sparse config unchanged\",eq(delta.configuration_unchanged,p.configuration_pin));\n check(\"sparse delta current bindings\",eq(delta.current.workflow,role(p,\"Workflow\").pin)&&eq(delta.current.activation,p.activation_pin));\n check(\"sparse delta no proof changes\",delta.source_changes===0&&delta.provider_changes===0&&delta.proof_control_changes===0&&delta.native_entries===0);\n const sparseCovered=path=>path===wp||path.startsWith(dir+\"/\");\n const paths=p.files.map(x=>x.path);\n check(\"ten staged files\",paths.length===10);\n check(\"distinct paths\",new Set(paths).size===paths.length);\n for(const f of p.files)check(\"sparse local coverage \"+f.path,sparseCovered(f.path));\n check(\"activation file staged\",p.files.some(f=>f.path===dir+\"/ACTIVATE.json\"&&eq(f.pin,p.activation_pin)));\n check(\"nine controls exact inventory\",eq(act.controls,p.files.filter(f=>f.path!==dir+\"/ACTIVATE.json\")));\n check(\"preflight copy basenames unique\",new Set(act.controls.map(x=>x.path.split(\"/\").pop())).size===act.controls.length);\n const localRoles={Driver:\"native162_driver.py\",Preflight:\"preflight.py\",Exporter:\"export_original.py\",Dedup:\"native162_dedup.py\",RuntimeBootstrap:\"runtime_bootstrap.py\",Workflow:wp};\n for(const [r,rel] of Object.entries(localRoles))check(\"staged control \"+r,p.files.some(f=>f.path===(r===\"Workflow\"?rel:dir+\"/\"+rel)&&eq(f.pin,role(p,r).pin)));\n const prefix=s=>s.slice(0,s.indexOf(\"      - name: Check \"));\n const suffix=s=>s.slice(s.indexOf(\"      - name: Report all original target results\"));\n check(\"workflow prefix unchanged except operation and sparse\",prefix(oldwf).replaceAll(\"106\",\"107\").replace(delta.old_block,delta.new_block)===prefix(wf));\n check(\"workflow suffix unchanged except operation\",suffix(oldwf).replaceAll(\"106\",\"107\")===suffix(wf));\n const runKeys=[...wf.matchAll(/native162_driver\\.py\" target ([^\\n]+)/g)].map(x=>x[1]);\n check(\"exact target execution order\",eq(runKeys,cfg.targets.map(x=>x.key)));\n check(\"two target steps\",runKeys.length===2);\n for(const t of cfg.targets){\n  const step='      - name: Check '+t.key+'\\n        if: \\${{ always() && steps.dedup.outputs.execute == \\'true\\' && steps.materialize.outcome == \\'success\\' }}\\n        timeout-minutes: 63\\n        env:\\n          GH_TOKEN: \\${{ github.token }}\\n        run: python3 \"$P196_PACKET/native162_driver.py\" target '+t.key;\n  check(\"target guarded unchanged \"+t.key,wf.includes(step));\n }\n check(\"permissions contents/actions read only\",wf.includes(\"permissions:\\n  contents: read\\n  actions: read\\n\")&&!wf.includes(\"contents: write\"));\n check(\"unique noncancel107 concurrency\",wf.includes(\"group: p196-2fda-checkpoint162-native107\\n  cancel-in-progress: false\"));\n check(\"single exact activation trigger\",wf.includes(\"branches: [main]\")&&wf.includes(\"paths:\\n      - '\"+dir+\"/ACTIVATE.json'\"));\n check(\"no106 staged mutation\",p.files.every(f=>!f.path.includes(\"hosted106\")));\n check(\"workflow run-attempt guard\",wf.includes(\"if: \\${{ github.run_attempt == 1 }}\"));\n for(const script of [\"preflight.py\",\"native162_dedup.py\",\"runtime_bootstrap.py\",\"native162_driver.py\",\"export_original.py\"]){\n  check(\"local workflow script covered \"+script,paths.includes(dir+\"/\"+script));\n }\n check(\"provider exact accepted source\",eq(cfg.parents[0].source,basisRow.source));\n check(\"provider exact accepted object\",eq(cfg.parents[0].object,basisRow.object));\n check(\"provider exact imports\",eq(cfg.parents[0].imports,basisRow.imports)&&eq(cfg.parents[0].imports,[\"Std\"]));\n check(\"provider locators unchanged\",eq(cfg.parents[0].locators,basisRow.locators));\n check(\"provider exact module\",cfg.parents[0].module===basisRow.module);\n check(\"basis105 binding\",eq(cfg.provenance.accepted_basis,input.basisPin));\n check(\"ledger105 binding\",eq(cfg.provenance.accepted_ledger,input.ledgerPin));\n check(\"source peer353 reused\",q.review.blob===\"0e8cba450a5183f9fae746b4139a6e42d0d56487\");\n check(\"source peer scalar selection\",eq(q.ordered_modules,cfg.targets.map(t=>t.module)));\n for(const t of cfg.targets){\n  const qt=q.targets.find(x=>x.module===t.module),raw=sources[t.module];\n  check(\"source exact \"+t.module,eq(H(raw),t.source));\n  for(const k of [\"key\",\"module\",\"namespace\",\"source\",\"imports\",\"endpoints\",\"ordered_public_endpoints\",\"ordered_audit_endpoints\",\"ordered_endpoint_headers\",\"expected_object\",\"current_source_invocations\",\"prior_source_invocation_count\",\"prior_native_calls\",\"native_status\",\"independent_source_peer\",\"pending_dependencies\"]){\n   check(\"peer target exact \"+t.key+\" \"+k,eq(t[k],qt[k]));\n  }\n  check(\"source-peer alias qualification \"+t.key,t.source_peer_status===\"CLOSED_CURRENT_SOURCE_API_NATIVE_PENDING\"&&qt.source_peer_status===\"CLOSED_PASS_CURRENT_SOURCE_API_NATIVE_PENDING\");\n  check(\"one accepted direct import \"+t.key,eq(t.imports,[basisRow.module]));\n  check(\"no pending current dependency \"+t.key,t.pending_dependencies.length===0);\n  check(\"current native0 \"+t.key,t.native_status===\"NEVER_STARTED\"&&t.current_source_invocations===0&&t.prior_source_invocation_count===0&&t.current_operation_native_entries===0&&t.expected_object===null);\n  check(\"source staged \"+t.key,p.files.some(f=>f.path===dir+\"/source/\"+t.module.replaceAll(\".\",\"/\")+\".lean\"&&eq(f.pin,t.source)));\n  const imports=[...raw.matchAll(/^import\\s+(\\S+)\\s*$/gm)].map(x=>x[1]);\n  const names=[...raw.matchAll(/^theorem\\s+([A-Za-z0-9_]+)/gm)].map(x=>t.namespace+\".\"+x[1]);\n  const prints=[...raw.matchAll(/^#print axioms\\s+(\\S+)\\s*$/gm)].map(x=>x[1].includes(\".\")?x[1]:t.namespace+\".\"+x[1]);\n  check(\"source import list \"+t.key,eq(imports,t.imports));\n  check(\"public exact endpoint order \"+t.key,eq(names,t.endpoints));\n  check(\"print exact endpoint order \"+t.key,eq(prints,t.endpoints));\n  check(\"source absent accepted reuse \"+t.key,!input.acceptedModuleNames.includes(t.module));\n  check(\"current binding exact accepted \"+t.key,t.current_import_bindings.length===1&&eq(t.current_import_bindings[0].source,basisRow.source)&&eq(t.current_import_bindings[0].object,basisRow.object));\n  check(\"provenance peer exact \"+t.key,cfg.provenance.source_peers.some(x=>x.module===t.module&&eq(x.source,t.source)&&eq(x.peer,q.review)));\n }\n check(\"activation source list exact\",eq(act.sources,cfg.targets.map(t=>t.source)));\n check(\"activation prior workflow genuine\",act.expected_prior_workflow.blob===\"fecc9f1e5c3fdec0e262745b31d58d0d9a3f22a6\");\n check(\"public claim exact operation\",claim.operation_id===act.operation_id&&claim.source_native_entries===0);\n check(\"public claim exact sources\",eq(claim.targets.map(t=>t.source),act.sources));\n check(\"public claim exact endpoints\",eq(claim.targets.map(t=>t.endpoints),cfg.targets.map(t=>t.endpoints)));\n check(\"continuing custody not new lease\",act.fence===null&&act.coordination_claim.qualification.includes(\"lost private session\"));\n check(\"claim receipt exact\",eq(act.coordination_claim.owned_comment,input.claimReceiptPin)&&eq(claim.owned_comment_receipt,input.claimReceiptPin));\n check(\"claim source pin exact\",eq(act.coordination_claim.pin,input.claimPin)&&eq(cfg.provenance.public_exact_source_claim,input.claimPin));\n check(\"receipt full readback recorded\",claimReceipt.readback_exact===true);\n check(\"original106 unmodified claim\",claim.independent_parallel_operation.status===\"ACTIVE_UNMODIFIED\"&&claim.independent_parallel_operation.native106_commit===act.coordination_claim.main_commit);\n return {schema:\"p196.native107.independent-focused-control-checks.v1\",rows,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass).length,preflight_delta:changes,qualification:\"Metadata/control bindings only. No execution of Python controls, Lean, checker, runtime restoration, provider codecs, inverse enumeration or prior mathematical reviews.\"};\n}",
  "input_pins": {
    "packet": {
      "blob": "cd83a5fe51f375753a84b979da0e16bdc9d626ab",
      "sha256": "b45f93fe65da41c0af8605d5d061b9d97aabd08b2a558f66eed61766a3c78d13",
      "bytes": 80928
    },
    "prior106": {
      "blob": "9d51bcd5b9a384239c880167b2f569abdfa01973",
      "sha256": "2fe383e41ca7191ffc47c8797c0df0d344440f053b55944ae49b7afdbd8343ff",
      "bytes": 1831664
    },
    "qualified_scalars": {
      "blob": "923a75576154869c585bb38def0cfd6c177b01bb",
      "sha256": "3ddc67bf375b08b30c34d7917f9851492f72d01d226dea44c881e175f2e79a64",
      "bytes": 16326
    },
    "checkout_delta": {
      "blob": "c3d3065f852125bb5f1c228588cc14ad11253c4e",
      "sha256": "5ef6401becd274be93c159ee25481b956f524277ff113c275094f042db3ec1eb",
      "bytes": 3051
    },
    "draft_workflow": {
      "blob": "47b51a743c38b352a7970529468932b52a7412a6",
      "sha256": "888f03e383b24078600508fbd0340abcc5755cbae7caa7cec586e457862dc510",
      "bytes": 3842
    },
    "claim": {
      "blob": "8cc3e73fe4f09be4c6adb9418a2b44719deb0f83",
      "sha256": "964578a3e4192074f677040247f2d0db5b027391315bf9e664d6bf69c484618c",
      "bytes": 3020
    },
    "claim_receipt": {
      "blob": "4d1a06396836a0182d7a6e59051b737d43a89966",
      "sha256": "eac91aa20b5fa702a60fa8f01c3e8e31b6b74067e40e18dbc8a5c1f58ad6aefb",
      "bytes": 718
    },
    "basis": {
      "blob": "716bfe4766577df3baf274d4c21dce7d4deb1ea9",
      "sha256": "bee397cbfd43f2813f205060cb3eaad449a9fbc3845985ec1ed4be2af52cd120",
      "bytes": 1905162
    }
  },
  "result": {
    "schema": "p196.native107.independent-focused-control-checks.v1",
    "rows": [
      {
        "label": "configuration complete raw identity",
        "pass": true
      },
      {
        "label": "activation complete raw identity",
        "pass": true
      },
      {
        "label": "prepared status",
        "pass": true
      },
      {
        "label": "exact counts",
        "pass": true
      },
      {
        "label": "actual list counts",
        "pass": true
      },
      {
        "label": "activation counts",
        "pass": true
      },
      {
        "label": "zero entry operation",
        "pass": true
      },
      {
        "label": "prior packet binding",
        "pass": true
      },
      {
        "label": "expected current main workflow",
        "pass": true
      },
      {
        "label": "Driver raw unchanged",
        "pass": true
      },
      {
        "label": "Driver identity unchanged",
        "pass": true
      },
      {
        "label": "Dedup raw unchanged",
        "pass": true
      },
      {
        "label": "Dedup identity unchanged",
        "pass": true
      },
      {
        "label": "RuntimeBootstrap raw unchanged",
        "pass": true
      },
      {
        "label": "RuntimeBootstrap identity unchanged",
        "pass": true
      },
      {
        "label": "control exact Driver",
        "pass": true
      },
      {
        "label": "control exact Preflight",
        "pass": true
      },
      {
        "label": "control exact Exporter",
        "pass": true
      },
      {
        "label": "control exact Workflow",
        "pass": true
      },
      {
        "label": "control exact Dedup",
        "pass": true
      },
      {
        "label": "control exact RuntimeBootstrap",
        "pass": true
      },
      {
        "label": "policy unchanged",
        "pass": true
      },
      {
        "label": "runtime artifact unchanged",
        "pass": true
      },
      {
        "label": "no literal audit substitution",
        "pass": true
      },
      {
        "label": "six preflight label/count lines only",
        "pass": true
      },
      {
        "label": "preflight exact allowed substitution",
        "pass": true
      },
      {
        "label": "exporter labels only",
        "pass": true
      },
      {
        "label": "sparse forward exact",
        "pass": true
      },
      {
        "label": "sparse reverse exact",
        "pass": true
      },
      {
        "label": "sparse unique block",
        "pass": true
      },
      {
        "label": "sparse noncone exact patterns",
        "pass": true
      },
      {
        "label": "sparse config unchanged",
        "pass": true
      },
      {
        "label": "sparse delta current bindings",
        "pass": true
      },
      {
        "label": "sparse delta no proof changes",
        "pass": true
      },
      {
        "label": "ten staged files",
        "pass": true
      },
      {
        "label": "distinct paths",
        "pass": true
      },
      {
        "label": "sparse local coverage research/checkpoints/2fda-native-symbolic/checkpoint162_hosted107/native162_driver.py",
        "pass": true
      },
      {
        "label": "sparse local coverage research/checkpoints/2fda-native-symbolic/checkpoint162_hosted107/native162-inputs.json",
        "pass": true
      },
      {
        "label": "sparse local coverage research/checkpoints/2fda-native-symbolic/checkpoint162_hosted107/native162_dedup.py",
        "pass": true
      },
      {
        "label": "sparse local coverage research/checkpoints/2fda-native-symbolic/checkpoint162_hosted107/runtime_bootstrap.py",
        "pass": true
      },
      {
        "label": "sparse local coverage research/checkpoints/2fda-native-symbolic/checkpoint162_hosted107/preflight.py",
        "pass": true
      },
      {
        "label": "sparse local coverage research/checkpoints/2fda-native-symbolic/checkpoint162_hosted107/export_original.py",
        "pass": true
      },
      {
        "label": "sparse local coverage research/checkpoints/2fda-native-symbolic/checkpoint162_hosted107/source/P196/Actual196FirstGrowingFifteenETwoBackwardScalar.lean",
        "pass": true
      },
      {
        "label": "sparse local coverage research/checkpoints/2fda-native-symbolic/checkpoint162_hosted107/source/P196/Actual196FirstGrowingFifteenETwoGrowingScalar.lean",
        "pass": true
      },
      {
        "label": "sparse local coverage .github/workflows/2fda-checkpoint162-native.yml",
        "pass": true
      },
      {
        "label": "sparse local coverage research/checkpoints/2fda-native-symbolic/checkpoint162_hosted107/ACTIVATE.json",
        "pass": true
      },
      {
        "label": "activation file staged",
        "pass": true
      },
      {
        "label": "nine controls exact inventory",
        "pass": true
      },
      {
        "label": "preflight copy basenames unique",
        "pass": true
      },
      {
        "label": "staged control Driver",
        "pass": true
      },
      {
        "label": "staged control Preflight",
        "pass": true
      },
      {
        "label": "staged control Exporter",
        "pass": true
      },
      {
        "label": "staged control Dedup",
        "pass": true
      },
      {
        "label": "staged control RuntimeBootstrap",
        "pass": true
      },
      {
        "label": "staged control Workflow",
        "pass": true
      },
      {
        "label": "workflow prefix unchanged except operation and sparse",
        "pass": true
      },
      {
        "label": "workflow suffix unchanged except operation",
        "pass": true
      },
      {
        "label": "exact target execution order",
        "pass": true
      },
      {
        "label": "two target steps",
        "pass": true
      },
      {
        "label": "target guarded unchanged construction-first-growing-fifteen-etwo-backward-scalar",
        "pass": true
      },
      {
        "label": "target guarded unchanged construction-first-growing-fifteen-etwo-growing-scalar",
        "pass": true
      },
      {
        "label": "permissions contents/actions read only",
        "pass": true
      },
      {
        "label": "unique noncancel107 concurrency",
        "pass": true
      },
      {
        "label": "single exact activation trigger",
        "pass": true
      },
      {
        "label": "no106 staged mutation",
        "pass": true
      },
      {
        "label": "workflow run-attempt guard",
        "pass": true
      },
      {
        "label": "local workflow script covered preflight.py",
        "pass": true
      },
      {
        "label": "local workflow script covered native162_dedup.py",
        "pass": true
      },
      {
        "label": "local workflow script covered runtime_bootstrap.py",
        "pass": true
      },
      {
        "label": "local workflow script covered native162_driver.py",
        "pass": true
      },
      {
        "label": "local workflow script covered export_original.py",
        "pass": true
      },
      {
        "label": "provider exact accepted source",
        "pass": true
      },
      {
        "label": "provider exact accepted object",
        "pass": true
      },
      {
        "label": "provider exact imports",
        "pass": true
      },
      {
        "label": "provider locators unchanged",
        "pass": true
      },
      {
        "label": "provider exact module",
        "pass": true
      },
      {
        "label": "basis105 binding",
        "pass": true
      },
      {
        "label": "ledger105 binding",
        "pass": true
      },
      {
        "label": "source peer353 reused",
        "pass": true
      },
      {
        "label": "source peer scalar selection",
        "pass": true
      },
      {
        "label": "source exact P196.Actual196FirstGrowingFifteenETwoBackwardScalar",
        "pass": true
      },
      {
        "label": "peer target exact construction-first-growing-fifteen-etwo-backward-scalar key",
        "pass": true
      },
      {
        "label": "peer target exact construction-first-growing-fifteen-etwo-backward-scalar module",
        "pass": true
      },
      {
        "label": "peer target exact construction-first-growing-fifteen-etwo-backward-scalar namespace",
        "pass": true
      },
      {
        "label": "peer target exact construction-first-growing-fifteen-etwo-backward-scalar source",
        "pass": true
      },
      {
        "label": "peer target exact construction-first-growing-fifteen-etwo-backward-scalar imports",
        "pass": true
      },
      {
        "label": "peer target exact construction-first-growing-fifteen-etwo-backward-scalar endpoints",
        "pass": true
      },
      {
        "label": "peer target exact construction-first-growing-fifteen-etwo-backward-scalar ordered_public_endpoints",
        "pass": true
      },
      {
        "label": "peer target exact construction-first-growing-fifteen-etwo-backward-scalar ordered_audit_endpoints",
        "pass": true
      },
      {
        "label": "peer target exact construction-first-growing-fifteen-etwo-backward-scalar ordered_endpoint_headers",
        "pass": true
      },
      {
        "label": "peer target exact construction-first-growing-fifteen-etwo-backward-scalar expected_object",
        "pass": true
      },
      {
        "label": "peer target exact construction-first-growing-fifteen-etwo-backward-scalar current_source_invocations",
        "pass": true
      },
      {
        "label": "peer target exact construction-first-growing-fifteen-etwo-backward-scalar prior_source_invocation_count",
        "pass": true
      },
      {
        "label": "peer target exact construction-first-growing-fifteen-etwo-backward-scalar prior_native_calls",
        "pass": true
      },
      {
        "label": "peer target exact construction-first-growing-fifteen-etwo-backward-scalar native_status",
        "pass": true
      },
      {
        "label": "peer target exact construction-first-growing-fifteen-etwo-backward-scalar independent_source_peer",
        "pass": true
      },
      {
        "label": "peer target exact construction-first-growing-fifteen-etwo-backward-scalar pending_dependencies",
        "pass": true
      },
      {
        "label": "source-peer alias qualification construction-first-growing-fifteen-etwo-backward-scalar",
        "pass": true
      },
      {
        "label": "one accepted direct import construction-first-growing-fifteen-etwo-backward-scalar",
        "pass": true
      },
      {
        "label": "no pending current dependency construction-first-growing-fifteen-etwo-backward-scalar",
        "pass": true
      },
      {
        "label": "current native0 construction-first-growing-fifteen-etwo-backward-scalar",
        "pass": true
      },
      {
        "label": "source staged construction-first-growing-fifteen-etwo-backward-scalar",
        "pass": true
      },
      {
        "label": "source import list construction-first-growing-fifteen-etwo-backward-scalar",
        "pass": true
      },
      {
        "label": "public exact endpoint order construction-first-growing-fifteen-etwo-backward-scalar",
        "pass": true
      },
      {
        "label": "print exact endpoint order construction-first-growing-fifteen-etwo-backward-scalar",
        "pass": true
      },
      {
        "label": "source absent accepted reuse construction-first-growing-fifteen-etwo-backward-scalar",
        "pass": true
      },
      {
        "label": "current binding exact accepted construction-first-growing-fifteen-etwo-backward-scalar",
        "pass": true
      },
      {
        "label": "provenance peer exact construction-first-growing-fifteen-etwo-backward-scalar",
        "pass": true
      },
      {
        "label": "source exact P196.Actual196FirstGrowingFifteenETwoGrowingScalar",
        "pass": true
      },
      {
        "label": "peer target exact construction-first-growing-fifteen-etwo-growing-scalar key",
        "pass": true
      },
      {
        "label": "peer target exact construction-first-growing-fifteen-etwo-growing-scalar module",
        "pass": true
      },
      {
        "label": "peer target exact construction-first-growing-fifteen-etwo-growing-scalar namespace",
        "pass": true
      },
      {
        "label": "peer target exact construction-first-growing-fifteen-etwo-growing-scalar source",
        "pass": true
      },
      {
        "label": "peer target exact construction-first-growing-fifteen-etwo-growing-scalar imports",
        "pass": true
      },
      {
        "label": "peer target exact construction-first-growing-fifteen-etwo-growing-scalar endpoints",
        "pass": true
      },
      {
        "label": "peer target exact construction-first-growing-fifteen-etwo-growing-scalar ordered_public_endpoints",
        "pass": true
      },
      {
        "label": "peer target exact construction-first-growing-fifteen-etwo-growing-scalar ordered_audit_endpoints",
        "pass": true
      },
      {
        "label": "peer target exact construction-first-growing-fifteen-etwo-growing-scalar ordered_endpoint_headers",
        "pass": true
      },
      {
        "label": "peer target exact construction-first-growing-fifteen-etwo-growing-scalar expected_object",
        "pass": true
      },
      {
        "label": "peer target exact construction-first-growing-fifteen-etwo-growing-scalar current_source_invocations",
        "pass": true
      },
      {
        "label": "peer target exact construction-first-growing-fifteen-etwo-growing-scalar prior_source_invocation_count",
        "pass": true
      },
      {
        "label": "peer target exact construction-first-growing-fifteen-etwo-growing-scalar prior_native_calls",
        "pass": true
      },
      {
        "label": "peer target exact construction-first-growing-fifteen-etwo-growing-scalar native_status",
        "pass": true
      },
      {
        "label": "peer target exact construction-first-growing-fifteen-etwo-growing-scalar independent_source_peer",
        "pass": true
      },
      {
        "label": "peer target exact construction-first-growing-fifteen-etwo-growing-scalar pending_dependencies",
        "pass": true
      },
      {
        "label": "source-peer alias qualification construction-first-growing-fifteen-etwo-growing-scalar",
        "pass": true
      },
      {
        "label": "one accepted direct import construction-first-growing-fifteen-etwo-growing-scalar",
        "pass": true
      },
      {
        "label": "no pending current dependency construction-first-growing-fifteen-etwo-growing-scalar",
        "pass": true
      },
      {
        "label": "current native0 construction-first-growing-fifteen-etwo-growing-scalar",
        "pass": true
      },
      {
        "label": "source staged construction-first-growing-fifteen-etwo-growing-scalar",
        "pass": true
      },
      {
        "label": "source import list construction-first-growing-fifteen-etwo-growing-scalar",
        "pass": true
      },
      {
        "label": "public exact endpoint order construction-first-growing-fifteen-etwo-growing-scalar",
        "pass": true
      },
      {
        "label": "print exact endpoint order construction-first-growing-fifteen-etwo-growing-scalar",
        "pass": true
      },
      {
        "label": "source absent accepted reuse construction-first-growing-fifteen-etwo-growing-scalar",
        "pass": true
      },
      {
        "label": "current binding exact accepted construction-first-growing-fifteen-etwo-growing-scalar",
        "pass": true
      },
      {
        "label": "provenance peer exact construction-first-growing-fifteen-etwo-growing-scalar",
        "pass": true
      },
      {
        "label": "activation source list exact",
        "pass": true
      },
      {
        "label": "activation prior workflow genuine",
        "pass": true
      },
      {
        "label": "public claim exact operation",
        "pass": true
      },
      {
        "label": "public claim exact sources",
        "pass": true
      },
      {
        "label": "public claim exact endpoints",
        "pass": true
      },
      {
        "label": "continuing custody not new lease",
        "pass": true
      },
      {
        "label": "claim receipt exact",
        "pass": true
      },
      {
        "label": "claim source pin exact",
        "pass": true
      },
      {
        "label": "receipt full readback recorded",
        "pass": true
      },
      {
        "label": "original106 unmodified claim",
        "pass": true
      }
    ],
    "passed": 146,
    "failed": 0,
    "preflight_delta": [
      {
        "line": 2,
        "before": "\"\"\"Bind original106 controls and first-entry source/provider identities before Lean.\"\"\"",
        "after": "\"\"\"Bind original107 controls and first-entry source/provider identities before Lean.\"\"\""
      },
      {
        "line": 15,
        "before": " assert act[\"operation_id\"]==\"2fda-native106-head18-eight-root-and-same-history-repairs\"",
        "after": " assert act[\"operation_id\"]==\"2fda-native107-independent-i15-e2-scalars\""
      },
      {
        "line": 29,
        "before": " assert cfg[\"counts\"]=={\"parents\":140,\"targets\":18,\"exports\":33}",
        "after": " assert cfg[\"counts\"]=={\"parents\":1,\"targets\":2,\"exports\":5}"
      },
      {
        "line": 30,
        "before": " assert len(cfg[\"parents\"])==140 and len(cfg[\"targets\"])==18",
        "after": " assert len(cfg[\"parents\"])==1 and len(cfg[\"targets\"])==2"
      },
      {
        "line": 50,
        "before": " report={\"schema\":\"p196.native106.control-preflight.v1\",\"status\":\"PASSED\",\"commit\":os.environ[\"GITHUB_SHA\"],\"run_id\":os.environ[\"GITHUB_RUN_ID\"],\"checked_controls\":rows,\"accepted_provider_count\":140,\"first_entry_sources\":act[\"sources\"],\"native_driver\":\"Original078 driver with pinned literal-audit allowlist, complete pp.deepTerms/maxSteps printing and ellipsis rejection; strict, same-object default replay, warning gate and proof resource limits unchanged.\",\"native_proof_invocations\":0,\"accepted_provider_compilations\":0}",
        "after": " report={\"schema\":\"p196.native107.control-preflight.v1\",\"status\":\"PASSED\",\"commit\":os.environ[\"GITHUB_SHA\"],\"run_id\":os.environ[\"GITHUB_RUN_ID\"],\"checked_controls\":rows,\"accepted_provider_count\":1,\"first_entry_sources\":act[\"sources\"],\"native_driver\":\"Original078 driver with pinned literal-audit allowlist, complete pp.deepTerms/maxSteps printing and ellipsis rejection; strict, same-object default replay, warning gate and proof resource limits unchanged.\",\"native_proof_invocations\":0,\"accepted_provider_compilations\":0}"
      },
      {
        "line": 52,
        "before": " print(json.dumps({\"control_preflight\":\"PASSED\",\"controls\":len(rows),\"targets\":18,\"accepted_parents\":140}),flush=True)",
        "after": " print(json.dumps({\"control_preflight\":\"PASSED\",\"controls\":len(rows),\"targets\":2,\"accepted_parents\":1}),flush=True)"
      }
    ],
    "qualification": "Metadata/control bindings only. No execution of Python controls, Lean, checker, runtime restoration, provider codecs, inverse enumeration or prior mathematical reviews."
  },
  "executions": 1,
  "qualification": "One metadata-only current control evaluation. Python controls, Lean, checker, provider restoration, codecs, prior source proofs 和 inverse enumeration were not executed."
}
