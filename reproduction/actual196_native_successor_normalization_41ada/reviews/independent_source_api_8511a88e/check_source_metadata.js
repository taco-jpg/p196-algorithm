return function reviewNativeSuccessorNormalization(input, H) {
  const checks = [];
  const check = (name, actual, expected) => {
    const ok = JSON.stringify(H.canonical(actual)) === JSON.stringify(H.canonical(expected));
    checks.push({ name, pass: ok, ...(ok ? {} : { actual, expected }) });
  };
  const assert = (name, value) => check(name, Boolean(value), true);
  const raw = input.raw_by_path;
  const json = path => JSON.parse(raw[path].raw);
  const manifest = JSON.parse(input.files.manifest.raw);
  const request = JSON.parse(input.files.request.raw);
  const source = input.files.source.raw;
  const sourceId = H.identity(source);
  const namespace = "Agent104.DFASafety.NativeEncodingCompleteness.NativeSuccessorNormalization";
  const expectedModule = "P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeSuccessorNormalization";
  const paths = Object.keys(manifest.files).sort();
  check("immutable source commit", input.commit.sha, input.config.commit);
  check("one source parent", input.commit.parents.length, 1);
  check("source module", manifest.module, expectedModule);
  check("source identity", sourceId, manifest.source);
  check("request source identity", request.source, manifest.source);
  check("request manifest identity", request.source_manifest, H.identity(input.files.manifest.raw));
  check("manifest source-only status", manifest.status, "UNCOMPILED_SOURCE_ONLY");
  check("manifest source-only", manifest.source_only, true);
  check("declared source paths", paths.length, 28);
  const treeRows = {};
  for (const r of input.directory) {
    if (r.type === "file") treeRows[r.name] = { sha:r.sha, size:r.size, type:"blob", mode:"100644" };
  }
  for (const [dir, sub] of Object.entries(input.subtrees)) {
    check("subtree not truncated " + dir, sub.truncated, false);
    const top = input.directory.find(r=>r.name === dir && r.type === "dir");
    check("subtree SHA " + dir, sub.sha, top.sha);
    for (const row of sub.tree) {
      if (row.type === "blob") treeRows[dir + "/" + row.path] = row;
    }
  }
  check("complete scoped file set", Object.keys(treeRows).sort(),
    [...paths, "review_request.json", "source_manifest.json"].sort());
  for (const p of paths) {
    const d = manifest.files[p], f = raw[p], r = treeRows[p];
    check("raw identity " + p, H.identity(f.raw), d);
    check("tree Git " + p, r.sha, d.git_blob);
    check("tree size " + p, r.size, d.bytes);
    check("tree mode " + p, r.mode, "100644");
  }
  for (const [p,k] of [["source_manifest.json","manifest"],["review_request.json","request"]]) {
    check("top-level Git " + p, treeRows[p].sha, H.identity(input.files[k].raw).git_blob);
    check("top-level size " + p, treeRows[p].size, H.identity(input.files[k].raw).bytes);
  }
  const requestPaths = {
    endpoint_plan:"endpoint_plan.json", endpoint_statements:"endpoint_statements.json",
    import_inventory:"import_inventory.json", semantic_contract:"semantic_contract.json",
    method_correspondence:"method_correspondence.json", proof_api_reference:"proof_api_reference.json",
    source_transport:"reference/published_source_transport.json",
    author_metadata_validation:"validation/source_metadata_validation.json"
  };
  for (const [k,p] of Object.entries(requestPaths)) check("request pinned " + k, request[k], H.identity(raw[p].raw));
  const plan=json("endpoint_plan.json"), statements=json("endpoint_statements.json"),
    record=json("source_record.json"), contract=json("semantic_contract.json"),
    inventory=json("import_inventory.json"), method=json("method_correspondence.json");
  for (const [label,obj] of [["plan",plan],["statements",statements],["record",record],["contract",contract]])
    check(label + " source identity", obj.source, sourceId);
  const publicNames=[...source.matchAll(/^theorem ([A-Za-z0-9_]+)\b/gm)].map(x=>x[1]);
  const expectedNames=["valid_fold_ready","successor_fold_eq_stepWord","native_edge_admitted"];
  check("three public declarations",publicNames,expectedNames);
  const endpoints=expectedNames.map(x=>namespace+"."+x);
  for (const [label,obj] of [["plan",plan],["record",record],["contract",contract]])
    check(label+" endpoints",obj.endpoints,endpoints);
  check("request endpoints",request.required_review_fields.endpoints,endpoints);
  check("exact axiom print order",[...source.matchAll(/^#print axioms (\S+)/gm)].map(x=>x[1]),expectedNames);
  const importLines = text => [...text.matchAll(/^import (P196\.\S+)$/gm)].map(x=>x[1]);
  check("target direct imports",importLines(source),["P196.FoldedDFAMonitor.FinitePrefixCertificate.Core"]);
  check("inventory direct imports",inventory.direct_p196_imports,importLines(source));
  check("inventory current source hash",inventory.source_sha256,sourceId.sha256);
  check("inventory current source size",inventory.source_bytes,sourceId.bytes);
  check("accepted count",inventory.accepted_import_module_count,13);
  check("pending count",inventory.pending_import_module_count,0);
  check("closure count",inventory.target_closure_module_count,14);
  check("inventory row count",inventory.modules.length,13);
  assert("no duplicate modules",new Set(inventory.modules.map(x=>x.module)).size===13);
  const origin=json("reference/accepted_inventory_origin.json");
  const accepted=JSON.parse(input.accepted_inventory_witness.raw);
  check("cached accepted inventory identity",H.identity(input.accepted_inventory_witness.raw),input.accepted_inventory_witness.id);
  const byName=Object.fromEntries(inventory.modules.map(x=>[x.module,x]));
  for (const row of inventory.modules) {
    const original=origin.modules.find(x=>x.module===row.module);
    const actual=accepted.modules.find(x=>x.module===row.module);
    check("original exact import row "+row.module,row,original);
    check("accepted compiled-pair exact row "+row.module,row,actual);
    const sr=input.import_sources[row.module];
    check("actual imported source identity "+row.module,H.identity(sr.raw),
      {sha256:row.source_sha256,bytes:row.source_bytes,git_blob:row.source_git_blob});
    check("actual imported source graph "+row.module,importLines(sr.raw),row.direct_p196_imports);
    assert("source path agrees with module "+row.module,row.source.endsWith("/"+row.module.replaceAll(".","/")+".lean"));
    assert("object path agrees with module "+row.module,row.object.endsWith("/"+row.module.replaceAll(".","/")+".olean"));
  }
  const reached=new Set();
  const visit=m=>{if(reached.has(m))return;assert("closure import exists "+m,Boolean(byName[m]));if(!byName[m])return;reached.add(m);byName[m].direct_p196_imports.forEach(visit);};
  inventory.direct_p196_imports.forEach(visit);
  check("exact transitive import closure",[...reached].sort(),Object.keys(byName).sort());
  assert("target is not an import",!reached.has(expectedModule));
  assert("no pending Prefix or Edge import",![...reached].some(m=>/PrefixAcceptanceContinuation|EdgeAcceptanceContinuation/.test(m)));
  for (const name of expectedNames) {
    const start=source.indexOf("theorem "+name+" ");
    const stop=source.indexOf(" := by",start);
    const text=source.slice(start,stop)+"\n";
    check("full public statement "+name,text,statements.statements[name].text);
    const id=H.identity(text),d=statements.statements[name];
    check("public statement identity "+name,id,{sha256:d.sha256,bytes:d.bytes,git_blob:d.git_blob});
  }
  assert("no admitted proof or new axiom",!/\b(sorry|admit|axiom|unsafe|run_tac|native_decide)\b/.test(source.replace(/^#print axioms.*$/gm,"")));
  assert("no new import or choice construction",!/\b(Classical\.choose|Classical\.choice|choose|noncomputable)\b/.test(source));
  assert("exact Word resolution opening",source.includes("open DecimalDigits FoldedDecimal Agent107.FoldedTransducer Agent107.FoldedDFA"));
  assert("exact existing Core opening",source.includes("open FinitePrefixCertificate"));
  const expectedDefs=[
    "def NativeFold.word (f : NativeFold) : Word :=\n  ⟨f.pairs, f.center.map (fun c => 2 * c)⟩",
    "def validFold (f : NativeFold) : Bool :=\n  f.pairs.all (fun p => decide (p ≤ 18)) &&\n  (match f.center with\n    | none => true\n    | some c => decide (c < 10)) &&\n  (match f.pairs with\n    | [] => match f.center with\n      | none => false\n      | some c => decide (0 < c)\n    | p :: _ => decide (0 < p))",
    "def scanColumns (q : Nat → Nat) : Nat → List Nat × Nat\n  | 0 => ([], 0)\n  | i + 1 =>\n      let previous := scanColumns q i\n      (previous.1 ++ [(q i + previous.2) % 10], (q i + previous.2) / 10)",
    "def normalizedDigits (q : Nat → Nat) (L : Nat) : List Nat :=\n  let result := scanColumns q L\n  if result.2 = 0 then result.1 else result.1 ++ [result.2]",
    "def foldDigits (digits : List Nat) : NativeFold :=\n  ⟨List.ofFn (fun i : Fin (digits.length / 2) =>\n      digits.getD i.val 0 + digits.getD (digits.length - 1 - i.val) 0),\n    if digits.length % 2 = 0 then none\n    else some (digits.getD (digits.length / 2) 0)⟩",
    "def successorFold (f : NativeFold) : NativeFold :=\n  foldDigits (normalizedDigits (columns f.word) (width f.word))"
  ];
  expectedDefs.forEach((d,i)=>assert("literal native algorithm definition "+i,source.includes(d)));
  const python=raw["reference/folded_dfa.py.txt"].raw;
  const extractPython=name=>{
    const start=python.indexOf("def "+name+"("),next=python.indexOf("\ndef ",start+1);
    return python.slice(start,next<0?python.length:next);
  };
  for (const row of method.methods) check("exact Python method identity "+row.name,H.identity(extractPython(row.name)),row.excerpt);
  check("exact Python excerpts",raw["reference/exact_native_methods.py.txt"].raw,
    extractPython("valid_fold")+"\n"+extractPython("successor_fold"));
  check("Python raw identity",H.identity(python),method.python_source);
  check("base 10",method.base,10);
  const frozen=json("reference/frozen_native_source_manifest.json"),recorded=json("reference/published_source_payload_record.json"),
    transport=json("reference/published_source_transport.json");
  const frozenRow=frozen.files.find(x=>x.path===recorded.path);
  check("exact saved Python manifest row",recorded,frozenRow);
  check("recorded Python SHA",recorded.sha256,H.identity(python).sha256);
  check("recorded Python size",recorded.bytes,H.identity(python).bytes);
  check("stored payload identity",H.identity(raw["reference/published_source_payload.b64"].raw),transport.payload);
  check("transport raw identity",transport.raw,H.identity(python));
  check("transport and method transport",method.source_transport,transport);
  const core=raw["reference/Core.lean.txt"].raw,defs=raw["reference/Agent107TransducerDefs.lean.txt"].raw,
    output=raw["reference/Agent107TransducerOutput.lean.txt"].raw,
    digits=raw["reference/LychrelDigitSums.lean.txt"].raw;
  for(const s of ["def fullCoefficients (w : Word)", "def width (w : Word)", "def columns (w : Word)", "def Ready (w : Word) : Prop :=", "def stepWord (w : Word) : Word :=", "def Closed {N : Nat} (M : DFA N) : Prop :=", "theorem ready_step_accepted {N : Nat} (M : DFA N) (hc : Closed M)"])
    assert("accepted Core API "+s,core.includes(s));
  assert("accepted Word structure",defs.includes("structure Word where\n  pairs : List Nat\n  center : Option Nat"));
  assert("accepted append-last API",output.includes("theorem ofFn_append_last (f : Nat → Nat) (k : Nat) :\n    List.ofFn (fun i : Fin (k+1) => f i.val) =\n      List.ofFn (fun i : Fin k => f i.val) ++ [f k]"));
  assert("accepted foldPrefix_congr API",output.includes("theorem foldPrefix_congr (L : Nat) (q r : Nat → Nat)\n    (h : ∀ i, i < L → q i = r i)"));
  const arithmetic = [
    "def reflected (d : Nat → Nat) (L : Nat) (i : Nat) : Nat :=\n  d (L - 1 - i)",
    "def columnSum (d : Nat → Nat) (L : Nat) (i : Nat) : Nat :=\n  d i + reflected d L i",
    "def carry (q : Nat → Nat) : Nat → Nat\n  | 0 => 0\n  | i + 1 => (q i + carry q i) / 10",
    "def output (q : Nat → Nat) (i : Nat) : Nat :=\n  (q i + carry q i) % 10",
    "def extended (q : Nat → Nat) (L i : Nat) : Nat :=\n  if i < L then output q i else carry q L",
    "def nextWidth (q : Nat → Nat) (L : Nat) : Nat :=\n  if carry q L = 0 then L else L + 1",
    "def nextColumns (q : Nat → Nat) (L : Nat) (i : Nat) : Nat :=\n  if carry q L = 0 then columnSum (output q) L i\n  else columnSum (extended q L) (L + 1) i"
  ];
  arithmetic.forEach((d,i)=>assert("accepted arithmetic definition "+i,digits.includes(d)));
  const api=json("proof_api_reference.json");
  for(const r of api.accepted_references)check("accepted reference API pin "+r.file,H.identity(raw[r.file].raw),r.pin);
  check("official Lean419 OfFn bytes",input.lean419_ofFn.raw,raw["reference/Lean419_List_OfFn.lean.txt"].raw);
  const lemmaExcerpts=json("reference/Lean419_List_Lemmas_API_excerpts.json");
  for (const s of lemmaExcerpts.snippets) {
    check("official Lean419 full source "+s.name,H.identity(input.lean419_list_lemmas.raw),s.full_source);
    check("official Lean419 exact excerpt "+s.name,input.lean419_list_lemmas.raw.slice(s.start_utf16_offset,s.start_utf16_offset+s.text.length),s.text);
  }
  for(const token of ["theorem ext_getElem {","theorem all_eq_true {","theorem mem_reverse {","theorem getElem?_reverse {"])
    assert("Lean419 accessed API "+token,input.lean419_list_lemmas.raw.includes(token));
  const stepStatement=statements.statements.successor_fold_eq_stepWord.text;
  check("unconditional normalization theorem",stepStatement,"theorem successor_fold_eq_stepWord (f : NativeFold) :\n    (successorFold f).word = stepWord f.word\n");
  assert("Ready derived from grammar only",statements.statements.valid_fold_ready.text.includes("(hvalid : validFold f = true) :\n    Ready f.word"));
  assert("Ready six-conjunct construction",source.includes("refine ⟨hpositive.1, hpositive.2, ?_, ?_, ?_, fold_full_word f.word⟩"));
  assert("same-M accepted closure use",source.includes("exact ready_step_accepted M hc hr ha"));
  assert("edge only assumes actual source equality",statements.statements.native_edge_admitted.text.includes("(hedge : successorFold source = target)"));
  assert("edge does not assume Ready",!statements.statements.native_edge_admitted.text.split(" :\n    Ready")[0].includes("Ready"));
  assert("no CutSupport premise or construction",!source.includes("CutSupport"));
  assert("no CNF or numeric-ID definition",!/^def\s+(?:CNF|Interprets|Id|Pool|Rc|Assignment)\b/m.test(source));
  const a=json("history/pre_review_refinement.json"),b=json("history/tactic_sequencing_refinement.json");
  let current=raw["history/initial_candidate.lean.txt"].raw;
  check("initial candidate pin",H.identity(current),a.before);
  for (const e of a.edits.slice().sort((x,y)=>y.start-x.start)) {
    check("first exact source edit at "+e.start,current.slice(e.start,e.start+e.before.length),e.before);
    current=current.slice(0,e.start)+e.after+current.slice(e.start+e.before.length);
  }
  check("first forward source exact",current,raw["history/refined_candidate.lean.txt"].raw);
  check("first after pin",H.identity(current),a.after);
  let back=current;
  for (const e of a.edits.slice().sort((x,y)=>y.after_start-x.after_start)) {
    check("first inverse span "+e.after_start,back.slice(e.after_start,e.after_start+e.after.length),e.after);
    back=back.slice(0,e.after_start)+e.before+back.slice(e.after_start+e.after.length);
  }
  check("first inverse exact",back,raw["history/initial_candidate.lean.txt"].raw);
  check("second initial pin",H.identity(current),b.before);
  for (const e of b.edits) {
    check("second forward count "+e.before.slice(0,50),current.split(e.before).length-1,1);
    current=current.replace(e.before,e.after);
  }
  check("final source exact",current,source);
  check("second after pin",H.identity(current),b.after);
  for(const e of b.edits.slice().reverse()){
    check("second inverse count "+e.after.slice(0,50),current.split(e.after).length-1,1);
    current=current.replace(e.after,e.before);
  }
  check("second inverse exact",current,raw["history/refined_candidate.lean.txt"].raw);
  check("first derivative count",a.edits.length,11);
  check("second derivative count",b.edits.length,3);
  for(const name of expectedNames){
    const extract=text=>{const p=text.indexOf("theorem "+name+" ");return text.slice(p,text.indexOf(" := by",p))+"\n";};
    check("initial public statement unchanged "+name,extract(raw["history/initial_candidate.lean.txt"].raw),statements.statements[name].text);
    check("refined public statement unchanged "+name,extract(raw["history/refined_candidate.lean.txt"].raw),statements.statements[name].text);
  }
  for (const key of ["actual_compile_receipt","actual_object","actual_official_receipt","actual_axiom_audits"]) {
    check("request null "+key,request[key],null);
    check("record null "+key,record[key],null);
  }
  check("no source execution authorization",record.execution_authorized,false);
  for (const k of ["subject_calls","proof_calls","original_intake_calls"])check("author no-call scope "+k,record[k],0);
  assert("interpreter semantics limitation explicit",contract.remaining.some(s=>s.includes("Python interpreter semantics")));
  assert("integer-chain limitation explicit",contract.remaining.some(s=>s.includes("integer_digits/fold_integer/realize_fold/reverse_add/is_palindrome")));
  assert("full current CNF limitation explicit",contract.remaining.some(s=>s.includes("whole-current-CNF")));
  const failed=checks.filter(x=>!x.pass);
  return {schema:"p196-native-successor-normalization-independent-source-metadata-checks-v1",
    reviewed_commit:input.config.commit,source:sourceId,status:failed.length?"FAIL":"PASS",
    checks:checks.length,passed:checks.length-failed.length,failed:failed.length,
    results:checks,public_endpoint_count:3,accepted_import_module_count:13,
    target_closure_module_count:14,source_only:true,
    subject_calls:0,compiler_calls:0,proof_calls:0,original_intake_calls:0,
    scope:"Pure source-text, identity, immutable-tree, exact API and import-map validation. This checker does not evaluate any subject function or certify compilation."};
};