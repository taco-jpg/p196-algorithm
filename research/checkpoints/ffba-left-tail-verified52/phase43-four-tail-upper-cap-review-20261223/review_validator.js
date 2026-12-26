function validateUpperPacket(input,H,decl) {
 const checks=[],check=(name,ok)=>checks.push({name,passed:!!ok});
 const {files,source,core583}=input,manifest=JSON.parse(files["manifest.json"]);
 const ins=H.inspectLeanSource(source),registry=JSON.parse(files["registry.json"]);
 const hdr=JSON.parse(files["complete_headers.json"]),api=JSON.parse(files["api_contracts.json"]);
 const bindings=JSON.parse(files["accepted_api_bindings.json"]),core=JSON.parse(files["accepted580_core.json"]);
 const review=JSON.parse(files["accepted580_review.json"]);
 check("source SHA",H.sha256(source)==="b3e10d68878559696bb8bfd030bf80ad43bb9abf4f34543ae863e889a6743086");
 check("source length",H.utf8(source).length===7812);
 check("local source equals full cloud source",source===files["RootEightPhaseFortyThreeFourTailUpper.lean"]);
 check("exact eighteen files",Object.keys(files).length===18);
 check("exact seventeen nonself manifest rows",manifest.files.length===17&&new Set(manifest.files.map(x=>x.path)).size===17);
 check("manifest matches exact inventory",Object.keys(files).every(x=>x==="manifest.json"||manifest.files.some(f=>f.path===x)));
 for(const row of manifest.files){check("file SHA "+row.path,H.sha256(files[row.path])===row.sha256);check("file bytes "+row.path,H.utf8(files[row.path]).length===row.bytes);}
 check("two explicit imports",JSON.stringify(ins.imports)===JSON.stringify(manifest.direct_imports)&&ins.imports.length===2);
 check("two audited endpoints",JSON.stringify(ins.audits)===JSON.stringify(registry.endpoints)&&ins.audits.length===2);
 check("six complete theorem headers",Object.keys(ins.declarations).length===6&&hdr.headers.length===6);
 const actualHeaders=Object.values(ins.declarations).map(x=>x.header.replace(/\s*:=\s*$/,"").trim());
 for(const h of hdr.headers)check("exact header "+h.split("\n")[0],actualHeaders.includes(h.trim()));
 check("registry exact source pin",registry.source_sha256===H.sha256(source)&&registry.source_bytes===H.utf8(source).length);
 check("all guards retained",["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 10000","set_option maxHeartbeats 4000000"].every(x=>source.includes(x)));
 check("no proof shortcut in candidate",!/\b(sorry|admit|axiom|native_decide|unsafe|run_tac)\b/.test(source));
 check("no unbound physical theorem",!source.includes("ReturningLeftCap")&&!source.includes("Q 43"));
 check("exact author580 core pin",H.sha256(files["accepted580_core.json"])===bindings.authority_sha256&&core.accepted_count===580&&core.pairs.length===580);
 check("matching existing580 review",review.accepted_count===580&&review.status==="PASS_ORIGINAL_EVIDENCE_ONLY"&&review.outputs["core580.json"].sha256===bindings.authority_sha256);
 check("actual author context579 distinguished",review.actual_execution_accepted_count===579);
 check("580 ordered metadata remains prefix of retained583",JSON.stringify(core.pairs)===JSON.stringify(core583.pairs.slice(0,580)));
 check("five exact full supporting sources",bindings.tuples.length===5);
 for(const t of bindings.tuples){
  const s=files[t.support_path],pair=core.pairs.find(x=>x.module===t.module);
  check("full supplier SHA "+t.module,H.sha256(s)===t.source_sha256);
  check("full supplier size "+t.module,H.utf8(s).length===t.source_bytes);
  check("full supplier imports "+t.module,JSON.stringify(H.inspectLeanSource(s).imports)===JSON.stringify(t.imports));
  check("accepted source/object/import tuple "+t.module,!!pair&&pair.source_sha256===t.source_sha256&&pair.object_sha256===t.object_sha256&&JSON.stringify(pair.imports)===JSON.stringify(t.imports));
 }
 for(const imp of ins.imports)check("direct import accepted "+imp,bindings.tuples.some(t=>t.module===imp));
 check("seven full source API contracts",Object.keys(api.contracts).length===7);
 for(const [name,contract] of Object.entries(api.contracts)){
  const s=files[api.origin[name]];
  check("exact defining text "+name,s.includes(contract));
  if(name!=="reverse_digits_macro")check("declared API "+name,new RegExp("(?:^|\\n)(?:private )?(?:theorem|def) "+name+"\\b","g").test(s));
 }
 check("macro identifies accepted private module",api.contracts.reverse_digits_macro.includes(String.fromCharCode(96)+"P196.UniformCapLeftTailDynamics.RootEightPhaseFifteenTwelveOneSecond"));
 check("macro identifies accepted complete private name",api.contracts.reverse_digits_macro.includes(String.fromCharCode(96)+"UniformCapLeftTailDynamics.PhaseFifteenTwelveOneSecond.reverse_digits_cons"));
 check("private target exact generic inlet",api.contracts.reverse_digits_cons.includes("(a : Nat) (A : List Nat) (c : Nat)"));
 const public40=decl(source,"phase40_twelve_source_head_upper"),public42=decl(source,"phase42_four_tail_head_upper");
 const obligations=[
 ["phase40 complete terminal10","(hmap40 : phase40Prefix (2::12::B)=(10::5::C)++[10])"],
 ["phase42 complete terminal4","(hmap42 : phase42Prefix (1::12::N)=(6::4::L)++[4])"],
 ["actual C reverse inlet1","(hCr : exitCarry C.reverse 1=1)"],
 ["actual aligned inlet01","(hNword : N=N152CarrySeparation.NeutralRunInverse.aligned C 0 1)"],
 ["genuine aligned tail quotient","let D := N152CarrySeparation.NeutralRunInverse.aligned R (c/10) 1"],
 ["genuine source reverse carry","let g := exitCarry R.reverse 1"],
 ["genuine target reverse carry","let q := exitCarry D.reverse 0"],
 ["actual reverse quotient","have hrq : r=(n+q)/10 := by"],
 ["nil B residual8","have hc : (8:Nat)=c := by"],
 ["nil C terminal4 contradiction","have hz : (5:Nat)=4 := by"],
 ["simp last-cell normalization","simpa [phase42AfterTwelve,digits,exitCarry,List.getLastD_concat]"],
 ["head C bound","C.headD 0≤12"],
 ["head L bound","L.headD 0≤8"]
 ];
 for(const [name,text] of obligations)check(name,source.includes(text));
 check("public phase40 no invented nonempty hypothesis",!public40.split(":= by")[0].includes("≠[]"));
 check("public phase42 no invented nonempty hypothesis",!public42.split(":= by")[0].includes("≠[]"));
 check("empty C explicitly handled",public42.includes("| nil =>")&&public42.includes("change N=[] at hNword"));
 check("empty L remains allowed",public42.includes("cases L with\n    | nil => decide"));
 check("source current author status remains pending",JSON.parse(files["status.json"]).native_result===null);
 return {schema:"p196-independent-source-data-checks/v1",status:checks.every(x=>x.passed)?"PASS":"FAIL",check_count:checks.length,checks,scope:"Text, hash, complete-source API, accepted metadata and statement checks only; mathematical source review is separately recorded.",compiler_calls:0,checker_calls:0,object_reads:0,proof_replays:0,archive_reads:0,numerical_census_calls:0};
}
