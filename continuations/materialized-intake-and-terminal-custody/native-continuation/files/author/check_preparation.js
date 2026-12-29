"use strict";
return function checkPreparation(preparerRaw, predecessorRaw, H) {
  const rows=[];function check(name,pass){rows.push({name,pass:!!pass});if(!pass)throw Error(name);}
  const doc=JSON.parse(predecessorRaw),records=Object.fromEntries(doc.records.map(r=>[r.role,{...r,complete_utf8:r.body}]));
  const names=doc.selection.controls.map(r=>r.path),before=Object.fromEntries(names.map(n=>[n,records["controls/"+n].body]));
  const api=new Function(preparerRaw)()(H),inspection=api.inspect(predecessorRaw);
  check("Inert status",inspection.status==="INERT_PREPARATION_ONLY");
  for(const k of ["donor_eligibility","actual_cache_availability","actual_member_count","actual_marker","generated_controls","actual_binding","actual_source_review","actual_authority","actual_controller","actual_native"])check("Pending "+k,inspection[k]===null);
  check("Exact known target",inspection.target.run_id==="52441574576"&&inspection.target.controller_commit==="bae9e5842ea58076f1ebaaca102e8846daa67429"&&inspection.target.attempt===1);
  check("Frozen source counts",inspection.expected_source_counts.active_modules===7492&&inspection.expected_source_counts.mathematical_inputs===8181&&inspection.expected_source_counts.native_inputs===8185);
  check("Current ownership",inspection.required_fences.assembly===29&&inspection.required_fences.transport===31);
  const codeOnly=preparerRaw.replace(/"(?:\\.|[^"\\])*"|\x27(?:\\.|[^\x27\\])*\x27/gs,"").replace(/\/\*[\s\S]*?\*\//g,"").replace(/\/\/[^\n]*/g,"");
  check("No author I/O calls outside literals",!/\b(?:tools|fetch|process|spawn|exec|writeFile|require)\s*[.(]/.test(codeOnly));
  check("Pending current Python manifest",preparerRaw.includes('manifest.authoring_execution={AST:null,syntax:null,python:null,tests:null,receipt:null'));
  check("Historical author results preserved",preparerRaw.includes('manifest.historical_authoring_execution=clone(manifest.authoring_execution)'));
  let missing=false;try{api.bind({predecessor_source_utf8:predecessorRaw,current_binding_utf8:null});}catch(e){missing=e.message==="Complete UTF8 body required before identity validation";}
  check("Missing741f rejects before emission",missing);
  const prefix=preparerRaw.slice(preparerRaw.indexOf("  const SOURCE ="),preparerRaw.indexOf("  function bind("));
  const internals=new Function("H",prefix+"\nreturn {parse,canonical};")(H);
  for(const [name,raw]of [["duplicate", '{"x":1,"x":2}'],["nested-duplicate",'{"x":{"y":1,"y":2}}'],["NaN",'{"x":NaN}'],["Infinity",'{"x":Infinity}'],["overflow-number",'{"x":1e999}'],["trailing",'{}{}']]){
    let rejected=false;try{internals.parse(raw);}catch(e){rejected=true;}check("Strict JSON rejects "+name,rejected);
  }
  check("JSON unicode escaped",internals.canonical({z:"\u4e2d",a:"\u{1F600}"})==='{"a":"\\ud83d\\ude00","z":"\\u4e2d"}');
  check("Python scalar key order",internals.canonical({"\u{10000}":1,"\ue000":2})==='{"\\ue000":2,"\\ud800\\udc00":1}');
  const segment=preparerRaw.slice(preparerRaw.indexOf("    const e=makeEdits(s.before);"),preparerRaw.indexOf("    const controls=s.names.map"));
  check("Exact renderer boundaries",segment.startsWith("    const e=makeEdits(s.before);")&&segment.includes("Only five executable controls changed"));
  const render=new Function("H","input","s","donor","members","old","oldControls",prefix+"\n"+segment+"\nreturn {built,changedMethods,changedControls};");
  const old=JSON.parse(records["binding-template.json"].body),donor=JSON.parse(records["donor.json"].body);
  donor.run_id="SYNTHETIC_WITNESS_ONLY";donor.marker={bytes:1,sha256:"a".repeat(64)};
  const s={doc,rows:records,names,before};
  const model=render(H,{predecessor_source_utf8:predecessorRaw},s,donor,Array(51),old,old.control_files);
  const current=model.built.current;
  check("Synthetic-only model",donor.run_id==="SYNTHETIC_WITNESS_ONLY");
  check("Five complete code pairs",model.built.pairs.length===5);
  check("Three changed existing methods",model.changedMethods.length===3);
  function defs(t){
    const starts=[...t.matchAll(/^def ([A-Za-z0-9_]+)\(/gm)],r={};
    for(let i=0;i<starts.length;i++)r[starts[i][1]]=t.slice(starts[i].index,i+1<starts.length?starts[i+1].index:t.length);
    return r;
  }
  const allowed={"compiler_policy_transition.py":new Set(["authorize"]),"compilation_progress.py":new Set(["require_donor_relation","load_donor"]),"cache_metadata_preflight.py":new Set()};
  for(const [name,changes]of Object.entries(allowed)){
    const a=defs(before[name]),b=defs(current[name]);check(name+" declaration domain",JSON.stringify(Object.keys(a))===JSON.stringify(Object.keys(b)));
    for(const n of Object.keys(a))check(name+" "+n+" exact finite declaration",changes.has(n)?a[n]!==b[n]:a[n]===b[n]);
  }
  for(const n of inspection.unchanged_controls)check("Whole unchanged "+n,before[n]===current[n]);
  const namesBefore=[...before["test_compiler_policy_transition.py"].matchAll(/^    def (test_[A-Za-z0-9_]+)\(self\):/gm)].map(x=>x[1]);
  const namesAfter=[...current["test_compiler_policy_transition.py"].matchAll(/^    def (test_[A-Za-z0-9_]+)\(self\):/gm)].map(x=>x[1]);
  check("Forty exact ordered names",namesBefore.length===40&&JSON.stringify(namesBefore)===JSON.stringify(namesAfter));
  check("Expected tests40 literal",current["test_compiler_policy_transition.py"].includes("EXPECTED_TESTS = 40"));
  for(const p of model.built.pairs){
    check("Before whole identity "+p.path,JSON.stringify(H.pin(p.before.complete_utf8))===JSON.stringify(p.before.identity));
    check("After whole identity "+p.path,JSON.stringify(H.pin(p.after.complete_utf8))===JSON.stringify(p.after.identity));
    let f=p.before.complete_utf8;
    for(let i=0;i<p.sequential_forward.length;i++){const q=p.sequential_forward[i];check(p.path+" forward preimage "+i,f.slice(q.offset,q.offset+q.remove.length)===q.remove);f=f.slice(0,q.offset)+q.insert+f.slice(q.offset+q.remove.length);}
    check("Forward equality "+p.path,f===p.after.complete_utf8);
    let b=p.after.complete_utf8;
    for(let i=0;i<p.sequential_inverse.length;i++){const q=p.sequential_inverse[i];check(p.path+" inverse preimage "+i,b.slice(q.offset,q.offset+q.remove.length)===q.remove);b=b.slice(0,q.offset)+q.insert+b.slice(q.offset+q.remove.length);}
    check("Whole inverse equality "+p.path,b===p.before.complete_utf8);
  }
  check("No generic progress-mode admission",current["compilation_progress.py"].includes("require(execution == DONOR_BOUND_EXECUTION,"));
  check("Complete prior object embedded",current["compilation_progress.py"].includes("DONOR_BOUND_EXECUTION = "));
  check("Fresh donor rejection active",current["test_compiler_policy_transition.py"].includes('changed_donor["compiler_policy_execution"]["mode"] = guard.MODE'));
  check("Restore mismatch rejection active",current["test_compiler_policy_transition.py"].includes('changed_donor["compiler_policy_execution"]["cache_restore_allowed"] = False'));
  check("Nested predecessor mutation rejected",current["test_compiler_policy_transition.py"].includes('"donor-ancestor"'));
  check("Gate is completely literal",before["final_full_gate.py"]===current["final_full_gate.py"]);
  check("Workflow only changes exact restore key",before["workflow.yml.in"].replace(JSON.parse(records["donor.json"].body).cache_key,inspection.target.cache_key)===current["workflow.yml.in"]);
  const output={
    schema:"p196.next-progress-preparation.author-checks.v1",
    status:"PASS_STATIC_PREPARATION_AND_QUALIFIED_RENDER_MODEL_ONLY",
    preparer:H.pin(preparerRaw),predecessor:H.pin(predecessorRaw),
    checks:rows,passed:rows.length,failed:0,
    render_model:{qualification:"Synthetic count51 and synthetic donor only; no current donor eligibility, source afterimage selection or Python execution.",member_count:51,pairs:model.built.pairs.length,forward_spans:model.built.pairs.reduce((n,p)=>n+p.sequential_forward.length,0),inverse_spans:model.built.pairs.reduce((n,p)=>n+p.sequential_inverse.length,0),changed_fixture_methods:model.changedMethods,unchanged_fixture_methods:37},
    actual_binding:null,actual_donor_eligibility:null,actual_Python:null,actual_source_approval:null,actual_cache:null,actual_native:null
  };
  return output;
};
