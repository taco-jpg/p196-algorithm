function checkNative117RuntimeFrames(R,H,regions,assignment){
 const checks=[],test=(name,fn)=>{let passed=false,error;try{passed=!!fn();}catch(e){error=String(e);}checks.push({name,passed,...(error?{error}:{})});};
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pin=(b,p)=>{const h=H(b);return ["bytes","sha256","git_blob"].every(k=>h[k]===p[k]);};
 const F=R.files,C=F["prepare_next_history_gate.py"],B=R.baseline.controller,D=JSON.parse(F["CONTROL_DELTA.json"]),FB=JSON.parse(F["FUNCTION_BINDINGS.json"]),rr=regions(C),br=regions(B);
 test("actual current core and sole DATA parent",()=>R.metadata.sha===R.core&&R.core==="af78dcf521d4ac0a1feab9b87c7258a573766139"&&R.metadata.tree.sha==="fd7a4a089f902709fd5665a4211776def4dc2f21"&&eq(R.metadata.parents.map(p=>p.sha),["07c0637b8d7b0667fb4c14a352bbee2387c50f2b"]));
 test("actual prefix tree",()=>R.prefix_binding.commit===R.core&&R.prefix_binding.root_tree===R.metadata.tree.sha&&R.prefix_binding.leaf.sha===R.tree.sha&&!R.tree.truncated);
 const targets=[["controller",B,C,"prepare_next_history_gate.py"],["reader",R.baseline.reader,F["git_origin_cache.py"],"git_origin_cache.py"],["workflow",R.baseline.workflow,F["research-serotine95-next-history.yml.txt"],"research-serotine95-next-history.yml.txt"],["source_review_contract",R.baseline.adapter,F["source_review_contract.py"],"source_review_contract.py"]];
 test("nineteen whole cross-file frames",()=>targets.reduce((n,[k])=>n+D[k].frames.length,0)===19);
 for(const [kind,before,after,path]of targets){
  test(kind+" actual baseline",()=>pin(before,D[kind].before)&&R.baseline.tree.tree.find(e=>e.path===path)?.sha===H(before).git_blob);
  let value=before;
  for(const f of D[kind].frames)test(kind+" forward "+f.id,()=>{if(value.split(f.before).length-1!==f.count)return false;value=value.split(f.before).join(f.after);return true;});
  test(kind+" whole forward",()=>value===after&&pin(after,D[kind].after));
  for(const f of [...D[kind].frames].reverse())test(kind+" inverse "+f.id,()=>{if(value.split(f.after).length-1!==f.count)return false;value=value.split(f.after).join(f.before);return true;});
  test(kind+" whole inverse",()=>value===before);
 }
 test("five changed23 literal top-level blocks",()=>eq(Object.keys(rr),Object.keys(br))&&eq(Object.keys(rr).filter(k=>rr[k]!==br[k]),["load_scope","bind_control_review","preflight","prepare","NativeGate"])&&Object.keys(rr).filter(k=>rr[k]===br[k]).length===23);
 for(const row of FB.controller)test("exact callable "+row.name,()=>pin(br[row.name],row.before)&&pin(rr[row.name],row.after)&&row.literal===(br[row.name]===rr[row.name]));
 for(const [name,frames]of Object.entries(D.controller.inner_replacements)){
  let value=br[name];
  test("whole inner frames "+name,()=>{for(const f of frames){if(value.split(f.before).length-1!==f.count)return false;value=value.split(f.before).join(f.after);}return value===rr[name];});
  test("whole inner inverse "+name,()=>{for(const f of [...frames].reverse()){if(value.split(f.after).length-1!==f.count)return false;value=value.split(f.after).join(f.before);}return value===br[name];});
 }
 const methods=s=>{const m=[...s.matchAll(/^    def (\w+)\(/gm)];return Object.fromEntries(m.map((x,i)=>[x[1],s.slice(x.index,m[i+1]?.index??s.length)]));},nm=methods(rr.NativeGate),bm=methods(br.NativeGate);
 test("seven NativeGate methods",()=>eq(Object.keys(nm),["__init__","sources","objects","require_integrity","direct_dependencies","stage","execute"]));
 for(const n of ["sources","objects","require_integrity","direct_dependencies","stage"])test("literal NativeGate."+n,()=>nm[n]===bm[n]);
 test("whole stage5290 pin",()=>pin(nm.stage,FB.native_stage.after)&&pin(bm.stage,FB.native_stage.before)&&H(nm.stage).bytes===5290);
 const oldnames=[...B.matchAll(/^([A-Z][A-Z0-9_]*)=/gm)].map(x=>x[1]),names=[...C.matchAll(/^([A-Z][A-Z0-9_]*)=/gm)].map(x=>x[1]);
 test("eleven global differences only",()=>eq(names.filter(n=>!oldnames.includes(n)||assignment(C,n)!==assignment(B,n)),["SOURCE_PACKET","EXPECTED_MODULES","EXPECTED_ENDPOINTS","EXPECTED_UNION114_MODULES","EXPECTED_NATIVE8_THREE_MODULES","EXPECTED_NATIVE8_CASES","EXPECTED_OLD_MODULES","TARGET_DESCRIPTOR_SHA","INPUT_PINS","CONTROL_FILES","EXECUTABLE_INPUT_FILES"])&&oldnames.every(n=>names.includes(n)));
 for(const n of ["BRANCH","WORKFLOW","FLAGS","CAP","BUDGET","ALLOWED","CONTROL_PATHS","FREEZE_FIELDS"])test("literal global "+n,()=>assignment(C,n)===assignment(B,n));
 test("literal limit/axiom functions",()=>["native_limits","child_limits","observed_axioms"].every(n=>rr[n]===br[n]));
 const wf=F["research-serotine95-next-history.yml.txt"],bw=R.baseline.workflow;
 test("literal native workflow resource shell",()=>wf.slice(wf.indexOf("          ulimit -v"),wf.indexOf("      - name: Preserve"))===bw.slice(bw.indexOf("          ulimit -v"),bw.indexOf("      - name: Preserve")).split(R.baseline.prefix).join(R.prefix));
 test("current workflow syntax-checks new installer",()=>wf.includes(R.prefix+"/restore_received_native8_three.py")&&!wf.includes(R.baseline.prefix)&&wf.includes("fetch-depth: 2")&&wf.includes("cancel-in-progress: false")&&wf.includes("timeout-minutes: 40"));
 test("workflow read permissions unchanged",()=>wf.includes("permissions:\n  contents: read\n  actions: read\n")&&!/workflow_dispatch|pull_request|contents: write/.test(wf));
 return {schema:"p196-native117-independent-runtime-frames-v1",status:checks.every(x=>x.passed)?"PASS":"FAIL",checks_passed:checks.filter(x=>x.passed).length,checks_failed:checks.filter(x=>!x.passed).length,checks};
}
