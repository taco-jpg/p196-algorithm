return function(H,rawByName,binding,mode='render') {
const FIXED={"public_common.py":{"bytes":19386,"sha256":"bda27802c726d9a89d647acc97a4b3a70567957a94a7962fa6ccbc2555dd7f67","git_blob":"4706b97c3dd3f1820903c7a45e57986ae0b3f7f9"},"public_products.py":{"bytes":12038,"sha256":"72f66fe066768c5a300694263821f013baf1697bb7e3d93d34e50d78dda64e8a","git_blob":"207950cdae8129a5ef8e5e6d2ca7dca24f953a1e"},"public_native_call.py":{"bytes":8752,"sha256":"1f3cf97339a7803332bc9f6edb01841e13ec690e3b52d15aaa888896c8f11579","git_blob":"c76f7d9f8a2179b2f32b7c829447b1892487c65a"},"canonical_delta_contract.py":{"bytes":16341,"sha256":"6a7d8974166bdb0499cb6c42deb2099f4f595d252e3f3386b4d226e6513b7d31","git_blob":"e98a1d6e37c7948f1e021b66871ebe541fe3044f"},"selection.json":{"bytes":133449,"sha256":"ef32252cef508a0b79db5430240e77b623fc6ba44573067da9f400422a4d2bc9","git_blob":"3614f61253e0890742f15993bb1aa44c57dd5356"},"test_canonical_delta.py":{"bytes":13276,"sha256":"3afb8538cef741c2aecd0e66cfc72988451b5dfd94e9fabd40632eacb6b999ce","git_blob":"8193a68b0ff926b6a22af99f7bfbe2e9e425a255"},"canonical_delta_verify.py":{"bytes":44996,"sha256":"f4a2e6da3a8135ce28c29dd73abfeffadb461bd59963c2b0b28a7f7807e020b9","git_blob":"b5b52837b4cf3c4539f57651ac771e8682a9e9ff"}};
const eq=(a,b)=>a&&b&&a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob,need=(v,m)=>{if(!v)throw Error(m)};
const hex=(s,n)=>typeof s==="string"&&new RegExp("^[0-9a-f]{"+n+"}$").test(s);
const pin=p=>p&&typeof p==="object"&&!Array.isArray(p)&&Object.keys(p).sort().join(",")==="bytes,git_blob,sha256"&&Number.isSafeInteger(p.bytes)&&p.bytes>=0&&p.bytes<=2147483648&&hex(p.git_blob,40)&&hex(p.sha256,64);
need(rawByName&&Object.keys(rawByName).sort().join("\n")===Object.keys(FIXED).sort().join("\n"),"EXACT_SEVEN_CONTROL_BODIES");
for(const[n,id]of Object.entries(FIXED))need(typeof rawByName[n]==="string"&&eq(H.pin(rawByName[n]),id),"WHOLE_CONTROL:"+n);
const selection=JSON.parse(rawByName["selection.json"]);
need(binding&&typeof binding==="object"&&!Array.isArray(binding),"ROOT_BINDING_REQUIRED");
need(Object.keys(binding).sort().join(",")===[
"schema","selection_status","repository","selection","baseline","target","Root_source_adoption","physical_actual","private_restore",
"remote_ref_writes","original_Actions_endpoint_requests","whole_repository_native_acceptance"].sort().join(","),"EXACT_BINDING_FIELDS");
need(binding.schema==="p196.public-canonical-delta.binding.v1"&&binding.selection_status==="ROOT_SELECTED_PUBLIC_CANONICAL_DELTA"
&&binding.repository==="taco-jpg/p196-algorithm"&&pin(binding.selection)&&pin(binding.Root_source_adoption)&&pin(binding.physical_actual),"EXACT_ROOT_RECORD_PINS");
need(eq(binding.selection,FIXED["selection.json"]),"EXACT_SOURCE_SELECTION");
for(const role of["baseline","target"]){
 const r=binding[role];need(r&&Object.keys(r).sort().join(",")==="commit,files,lean_tree,tree"
 &&["commit","tree","lean_tree"].every(k=>hex(r[k],40))&&Number.isSafeInteger(r.files)&&r.files>=112010&&r.files<=120000,"SNAPSHOT:"+role);
}
need(binding.baseline.lean_tree===selection.baseline_lean_tree&&binding.target.lean_tree===selection.target_lean_tree
&&binding.target.files===binding.baseline.files+36&&binding.baseline.commit!==binding.target.commit,"EXACT_36_ADDITIVE_NATIVE_BOUNDARY");
need(binding.private_restore===false&&binding.remote_ref_writes===false&&binding.original_Actions_endpoint_requests===0
&&Number.isSafeInteger(binding.original_Actions_endpoint_requests)&&binding.whole_repository_native_acceptance===null,"NO_AUTHORITY_PROMOTION");
const bindingRaw=JSON.stringify(binding,null,2)+"\n";
const controlRows={...FIXED,"root_binding.json":H.pin(bindingRaw)};
const manifest={schema:"p196.public-canonical-delta.controls.v1",files:controlRows};
const manifestRaw=JSON.stringify(manifest,null,2)+"\n",manifestPin=H.pin(manifestRaw);
const dollar="$";
const workflow=[
"name: Fresh canonical33 public verification",
"on:",
"  push:",
"    branches:",
"      - organization/synthetic-migration-fixtures-01",
"    paths:",
"      - .github/workflows/verify-public-p196-canonical-delta.yml",
"      - .github/public-p196-canonical-delta/**",
"permissions:",
"  contents: read",
"concurrency:",
"  group: p196-canonical33-"+binding.target.commit,
"  cancel-in-progress: false",
"jobs:",
"  delta:",
"    runs-on: ubuntu-24.04",
"    timeout-minutes: 360",
"    steps:",
"      - name: Check out immutable additive controls",
"        uses: actions/checkout@11d5960a326750d5838078e36cf38b85af677262",
"        with:",
"          ref: "+dollar+"{{ github.sha }}",
"          path: canonical-controls",
"          fetch-depth: 1",
"          persist-credentials: false",
"          sparse-checkout-cone-mode: false",
"          sparse-checkout: /.github/public-p196-canonical-delta/",
"      - name: Check out the exact additive source and its parent",
"        uses: actions/checkout@11d5960a326750d5838078e36cf38b85af677262",
"        with:",
"          ref: "+binding.target.commit,
"          path: canonical-source",
"          fetch-depth: 2",
"          persist-credentials: false",
"          sparse-checkout-cone-mode: false",
"          sparse-checkout: |",
"            /lean/",
"            /tools/verify.py",
"            /tools/lean_source.py",
"            /tools/registry_fragments.py",
"            /.gitattributes",
"            /AGENTS.md",
"      - name: Authenticate controls and run24 cases then fresh52 native closure",
"        id: native",
"        timeout-minutes: 350",
"        run: |",
"          set -euo pipefail",
'          driver="$GITHUB_WORKSPACE/canonical-controls/.github/public-p196-canonical-delta/canonical_delta_verify.py"',
"          printf '%s  %s\\n' '"+FIXED["canonical_delta_verify.py"].sha256+"' \"$driver\" | sha256sum --check --strict",
'          python3 -I -B "$driver" --repo "$GITHUB_WORKSPACE/canonical-source" --evidence "$RUNNER_TEMP/p196-canonical-delta-evidence" --manifest-sha256 '+manifestPin.sha256,
"      - name: Retain complete successful52 object and trace bytes",
"        if: success()",
"        timeout-minutes: 6",
"        uses: actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02",
"        with:",
"          name: p196-canonical33-objects-"+dollar+"{{ github.run_id }}-"+dollar+"{{ github.run_attempt }}",
"          path: "+dollar+"{{ runner.temp }}/p196-canonical-delta-runtime/canonical-objects",
"          if-no-files-found: error",
"          include-hidden-files: true",
"          retention-days: 30",
"          compression-level: 6",
"          overwrite: false",
"      - name: Retain complete diagnostics for every outcome",
"        if: always()",
"        timeout-minutes: 3",
"        uses: actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02",
"        with:",
"          name: p196-canonical33-evidence-"+dollar+"{{ github.run_id }}-"+dollar+"{{ github.run_attempt }}",
"          path: |",
"            "+dollar+"{{ runner.temp }}/p196-canonical-delta-evidence",
"            "+dollar+"{{ runner.temp }}/p196-canonical-delta-runtime/diagnostic-census.json",
"          if-no-files-found: warn",
"          include-hidden-files: true",
"          retention-days: 30",
"          compression-level: 6",
"          overwrite: false",
""
].join("\n");
const out={...rawByName,"root_binding.json":bindingRaw,"control_manifest.json":manifestRaw};
const rows=Object.entries(out).map(([name,body])=>({operation:"A",path:".github/public-p196-canonical-delta/"+name,before:null,after:{mode:"100644",type:"blob",git_blob:H.pin(body).git_blob,bytes:H.pin(body).bytes},identity:H.pin(body)}));
rows.push({operation:"A",path:selection.new_workflow_path,before:null,after:{mode:"100644",type:"blob",git_blob:H.pin(workflow).git_blob,bytes:H.pin(workflow).bytes},identity:H.pin(workflow)});
need(rows.length===10&&new Set(rows.map(r=>r.path)).size===10,"TEN_DISJOINT_ADDITIONS");
need(workflow.split("run: |\n")[1].split("      - name:")[0].length<=21000,"RUN_STEP_LENGTH");
if(mode==="files")return {...Object.fromEntries(Object.entries(out).map(([n,b])=>[".github/public-p196-canonical-delta/"+n,b])),[selection.new_workflow_path]:workflow};
need(mode==="render","EXACT_RENDER_MODE");
return {schema:"p196.public-canonical-delta.rendered-proposal.v1",status:"DETACHED_SOURCE_PROPOSAL_ONLY",
binding:bindingRaw,manifest:manifestRaw,workflow,operations:rows,
fixed_source_inputs:FIXED,existing_7492_workflow_and_controls:"UNCHANGED",
actual_CI_commit:null,actual_CI_tree:null,ref_update:null,activation:null,actual_24_cases:null,actual_52_native:null,
full_current_native_acceptance:null,Root_publication:null};
};