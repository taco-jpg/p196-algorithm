function review234CustodyAndDeltas(F, A, H) {
  const rows = [];
  const ok = (id, condition, evidence) => rows.push({id, pass:!!condition, ...(evidence===undefined?{}:{evidence})});
  const same = (a,b) => H.canon(a) === H.canon(b);
  const clone = v => JSON.parse(JSON.stringify(v));
  const cache = new Map();
  const fp = raw => { if(!cache.has(raw)) cache.set(raw,H.fingerprint(raw)); return cache.get(raw); };
  const matches = (raw,p) => typeof raw==="string" && p && ["bytes","sha256","git_blob_sha1"].every(k=>fp(raw)[k]===p[k]);
  const J = p => JSON.parse(F[p]);
  const manifest = J("FILE_MANIFEST.json"), readback=JSON.parse(A.readback), descriptor=JSON.parse(A.descriptor);
  ok("custody.body_count",Object.keys(F).length===198 && manifest.files.length===197 && readback.files.length===198);
  ok("custody.manifest_names_unique",new Set(manifest.files.map(r=>r.path)).size===197);
  ok("custody.whole_carrier",matches(A.carrier,{bytes:7456268,sha256:"4cd2f833670331ffc7f58555051c624e0bf7d9c8fe684c94c320650fd464b1fe",git_blob_sha1:"9b8979a4bb02353db7c4dded4fb8126cacaa9773"}));
  for(const row of manifest.files) ok("manifest:"+row.path,matches(F[row.path],row),fp(F[row.path]));
  ok("manifest.self_pin",matches(F["FILE_MANIFEST.json"],readback.manifest));
  for(const row of readback.files) ok("author_readback:"+row.path,matches(F[row.path],row));
  const exactNames=[...manifest.files.map(r=>r.path),"FILE_MANIFEST.json"].sort();
  ok("custody.no_extra_or_missing_members",same(Object.keys(F).sort(),exactNames));
  const D=J("EXACT_CONTROLLER_DELTA.json");
  ok("controller.group_counts",D.runner.length===6 && D.workflow.length===8 && D.runner_group_count===6 && D.workflow_group_count===8);
  function replaceExactly(raw,before,after,n,label) {
    const count=raw.split(before).length-1;
    ok(label+".occurrences",before.length>0 && count===n,{expected:n,actual:count});
    if(count!==n) throw new Error("Text occurrence mismatch: "+label);
    return raw.split(before).join(after);
  }
  for(const [kind,path] of [["runner","HOSTED_RUNNER.py"],["workflow","HOSTED_WORKFLOW.yml.txt"]]) {
    const beforePath="history/original234_packet/"+path, before=F[beforePath], after=F[path];
    ok(kind+".baseline_pin",matches(before,D.baseline[kind]));
    ok(kind+".current_pin",matches(after,D.current[kind]));
    let forward=before;
    for(const g of D[kind]) forward=replaceExactly(forward,g.before,g.after,g.count,kind+".forward."+g.id);
    ok(kind+".whole_forward",forward===after);
    let inverse=after;
    for(const g of [...D[kind]].reverse()) inverse=replaceExactly(inverse,g.after,g.before,g.count,kind+".inverse."+g.id);
    ok(kind+".whole_inverse",inverse===before);
  }
  const M=J("EXACT_METADATA_DELTA.json");
  ok("metadata.declared_counts",M.documents.length===10 && M.document_count===10 && M.operation_count===359 &&
     M.documents.reduce((n,d)=>n+d.operations.length,0)===359);
  function atParent(value,path) { let p=value; for(const key of path.slice(0,-1)) p=p[key]; return [p,path.at(-1)]; }
  function patch(value,op,backward,label) {
    const [p,key]=atParent(value,op.path);
    const exists=Object.prototype.hasOwnProperty.call(p,key);
    const expectedExists=backward?op.op!=="remove":op.op!=="add";
    const expected=backward?op.after:op.before;
    ok(label+".precondition",exists===expectedExists && (!expectedExists || same(p[key],expected)));
    if(exists!==expectedExists || (expectedExists && !same(p[key],expected))) throw new Error("Metadata precondition mismatch: "+label);
    if((!backward && op.op==="remove") || (backward && op.op==="add")) delete p[key];
    else p[key]=clone(backward?op.before:op.after);
  }
  function restoreKeyOrder(value,model) {
    if(Array.isArray(model)) return value.map((v,i)=>restoreKeyOrder(v,model[i]));
    if(model && typeof model==="object") {
      const out={};
      for(const k of Object.keys(model)) out[k]=restoreKeyOrder(value[k],model[k]);
      return out;
    }
    return value;
  }
  for(const d of M.documents) {
    ok("metadata."+d.path+".pins",matches(F[d.before_path],d.before)&&matches(F[d.path],d.after));
    ok("metadata."+d.path+".op_count",d.operation_count===d.operations.length);
    const before=J(d.before_path),after=J(d.path),forward=clone(before),inverse=clone(after);
    d.operations.forEach((o,i)=>patch(forward,o,false,"metadata."+d.path+".forward."+i));
    ok("metadata."+d.path+".semantic_forward",same(forward,after));
    [...d.operations].reverse().forEach((o,i)=>patch(inverse,o,true,"metadata."+d.path+".inverse."+i));
    ok("metadata."+d.path+".semantic_inverse",same(inverse,before));
    ok("metadata."+d.path+".whole_forward_with_retained_order",JSON.stringify(restoreKeyOrder(forward,after),null,2)+"\n"===F[d.path]);
    ok("metadata."+d.path+".whole_inverse_with_retained_order",JSON.stringify(restoreKeyOrder(inverse,before),null,2)+"\n"===F[d.before_path]);
  }
  const I=J("INPUT_BINDINGS.json");
  ok("input.pin_path_sets",same(Object.keys(I.pins).sort(),Object.keys(I.pin_paths).sort()));
  for(const [name,pin] of Object.entries(I.pins)) ok("input.pin:"+name,matches(F[I.pin_paths[name]],pin),{path:I.pin_paths[name]});
  const paths={runner:"HOSTED_RUNNER.py",workflow:"HOSTED_WORKFLOW.yml.txt",template:"ACTIVATION.TEMPLATE.json",inputs:"INPUT_BINDINGS.json",
    source:"source/OneEightLow111FiveThirteenNineSuccessor.lean.txt",full_audit:"source/OneEightLow111FiveThirteenNineSuccessorAudit.lean.txt"};
  for(const [k,p] of Object.entries(paths)) ok("descriptor.operative."+k,matches(F[p],descriptor.operative[k]));
  return {schema:"p196-uniform-independent-234repair01-custody-delta-review-v1",rows,passed:rows.filter(r=>r.pass).length,failed:rows.filter(r=>!r.pass).length,
    body_pins:Object.fromEntries(Object.entries(F).map(([p,raw])=>[p,fp(raw)])),native_receipts_parsed:false,author_code_executed:false};
}
