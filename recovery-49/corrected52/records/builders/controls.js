return function(H,R){
const ok=(v,m)=>{if(!v)throw Error(m)},enc=v=>JSON.stringify(v,null,2)+"\n";
function one(s,a,b,label){const i=s.indexOf(a);ok(i>=0&&s.indexOf(a,i+a.length)<0,"ONE_SPAN:"+label);return s.slice(0,i)+b+s.slice(i+a.length);}
const selected=JSON.parse(R.selection),oldSelected=JSON.parse(R.old_selection);
ok(selected.target_lean_tree==="e51eb99c6230e559add7d33d51da7213ea4e4f6d"&&oldSelected.target_lean_tree==="3ab9d4ab1c2e9364b443db3730f9974c3986c5bb","EXACT_TARGETS");
const contract=one(R.contract,oldSelected.target_lean_tree,selected.target_lean_tree,"CONTRACT");
let tests=one(R.tests,"CONTRACT_PIN="+JSON.stringify(H.pin(R.contract)),"CONTRACT_PIN="+JSON.stringify(H.pin(contract)),"TEST_CONTRACT");
tests=one(tests,"SELECTION_PIN="+JSON.stringify(H.pin(R.old_selection)),"SELECTION_PIN="+JSON.stringify(H.pin(R.selection)),"TEST_SELECTION");
const driverLine=R.driver.match(/^PINS=(.*)$/m);ok(driverLine,"DRIVER_PIN_LINE");
const pins=JSON.parse(driverLine[1]);pins["canonical_delta_contract.py"]=H.pin(contract);pins["selection.json"]=H.pin(R.selection);pins["test_canonical_delta.py"]=H.pin(tests);
const driver=one(R.driver,driverLine[0],"PINS="+JSON.stringify(pins),"DRIVER_PINS");
const fixedLine=R.renderer.match(/^const FIXED=(.*);$/m);ok(fixedLine,"RENDERER_PIN_LINE");
const fixed=JSON.parse(fixedLine[1]);fixed["canonical_delta_contract.py"]=H.pin(contract);fixed["selection.json"]=H.pin(R.selection);fixed["test_canonical_delta.py"]=H.pin(tests);fixed["canonical_delta_verify.py"]=H.pin(driver);
let renderer=one(R.renderer,fixedLine[0],"const FIXED="+JSON.stringify(fixed)+";","RENDERER_PINS");
const previous=JSON.parse(R.previous_render);ok(previous.operations.length===10,"TEN_PREDECESSORS");
const predecessors=Object.fromEntries(previous.operations.map(o=>[o.path,o.after]));
const oldBlock='const rows=Object.entries(out).map(([name,body])=>({operation:"A",path:".github/public-p196-canonical-delta/"+name,before:null,after:{mode:"100644",type:"blob",git_blob:H.pin(body).git_blob,bytes:H.pin(body).bytes},identity:H.pin(body)}));\nrows.push({operation:"A",path:selection.new_workflow_path,before:null,after:{mode:"100644",type:"blob",git_blob:H.pin(workflow).git_blob,bytes:H.pin(workflow).bytes},identity:H.pin(workflow)});\nneed(rows.length===10&&new Set(rows.map(r=>r.path)).size===10,"TEN_DISJOINT_ADDITIONS");';
const newBlock='const PREDECESSOR='+JSON.stringify(predecessors)+';\nconst currentFiles={...Object.fromEntries(Object.entries(out).map(([n,b])=>[".github/public-p196-canonical-delta/"+n,b])),[selection.new_workflow_path]:workflow};\nneed(Object.keys(currentFiles).sort().join("\\n")===Object.keys(PREDECESSOR).sort().join("\\n"),"EXACT_EXISTING_TEN_PATHS");\nconst rows=[];for(const[path,body]of Object.entries(currentFiles)){const before=PREDECESSOR[path],id=H.pin(body),after={mode:"100644",type:"blob",git_blob:id.git_blob,bytes:id.bytes};if(before.git_blob!==after.git_blob||before.bytes!==after.bytes)rows.push({operation:"M",path,before,after,identity:id});}\nneed(rows.length===7&&new Set(rows.map(r=>r.path)).size===7,"SEVEN_EXPLICIT_CONTROL_REBINDINGS");';
renderer=one(renderer,oldBlock,newBlock,"EXPLICIT_CONTROL_PREIMAGES");
const lines=["      - name: Print complete bounded selected native diagnostics","        if: always()","        timeout-minutes: 2","        run: |","          set -euo pipefail","          ulimit -v 524288","          ulimit -t 90","          ulimit -s 65536","          python3 -I -B - \"$RUNNER_TEMP/p196-canonical-delta-evidence\" <<'PY'",...R.diagnostics.trimEnd().split("\n").map(x=>"          "+x),"          PY"];
renderer=one(renderer,'"          overwrite: false",\n""\n].join("\\n");','"          overwrite: false",\n'+lines.map(x=>JSON.stringify(x)).join(",\n")+',\n""\n].join("\\n");',"APPEND_DIAGNOSTICS");
renderer=one(renderer,'status:"DETACHED_SOURCE_PROPOSAL_ONLY"','status:"DETACHED_SOURCE_REBINDING_ONLY"',"STATUS");
renderer=one(renderer,'need(workflow.split("run: |\\n")[1].split("      - name:")[0].length<=21000,"RUN_STEP_LENGTH");','need(workflow.split("run: |\\n").slice(1).every(s=>s.split("      - name:")[0].length<=21000),"EVERY_RUN_STEP_LENGTH");',"ALL_STEP_BOUNDS");
const query=JSON.parse(R.type_query_plan);for(const row of query.records){const source=selected.new_sources.find(x=>x.module===row.module);ok(source,"QUERY_DOMAIN");row.source=source.source;}
const binding=JSON.parse(previous.binding);binding.selection=H.pin(R.selection);binding.target={commit:null,tree:"1e4cefc9adc7ba736ea4bba60b023c519441d20b",lean_tree:selected.target_lean_tree,files:112046};binding.Root_source_adoption=null;binding.physical_actual=null;
return{contract,tests,driver,renderer,type_query_plan:enc(query),binding_template:enc(binding)};
};