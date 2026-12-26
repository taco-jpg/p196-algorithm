function validatePhase5153(files) {
  const H=Function(files["integrity_helpers.js"]+";return {sha256,utf8,inspectLeanSource,stripLeanCommentsAndStrings};")();
  const checks=[],check=(name,pass)=>checks.push({name,pass:!!pass});
  const source=files["RootEightPhaseFiftyOneFiftyThreeComplete.lean"];
  const headers=JSON.parse(files["complete_headers.json"]),registry=JSON.parse(files["endpoint_registry.json"]);
  const defs=JSON.parse(files["complete_definitions.json"]),apis=JSON.parse(files["api_contracts.json"]);
  const deps=JSON.parse(files["dependency_bindings.json"]),core=JSON.parse(files["accepted_context/core601.json"]);
  const review=JSON.parse(files["accepted_context/review601.json"]),frames=JSON.parse(files["literal_frames.json"]);
  const got=H.inspectLeanSource(source);
  check("frozen source hash",H.sha256(source)==="f2e7970fc9a4bdee9ba216dcf43470f93e42abe0ff031fdfd47c6fe1330b2c60");
  check("source bytes",H.utf8(source).length===17619);
  check("registry current source",registry.source_sha256===H.sha256(source)&&registry.source_bytes===17619);
  check("native pending",registry.status==="SOURCE_ONLY_NATIVE_PENDING"&&registry.own_compiler_calls===0&&registry.own_checker_calls===0);
  check("one direct accepted import",JSON.stringify(got.imports)===JSON.stringify(["P196.UniformCapLeftTailDynamics.RootEightPhaseFiftyHeadExclusion"]));
  check("four public audits",got.audits.length===4&&JSON.stringify(got.audits)===JSON.stringify(registry.endpoints));
  check("seven declarations",Object.keys(got.declarations).length===7&&Object.keys(headers.headers).length===7);
  for(const [name,header] of Object.entries(headers.headers))check("full header "+name,got.declarations[name]?.header===header);
  check("four own definitions",defs.length===4);
  for(const d of defs)check("full definition "+d.name,source.includes(d.full_text));
  check("no admissions or proof evaluation",!(/\b(sorry|admit|axiom|native_decide|run_tac|unsafe)\b/.test(H.stripLeanCommentsAndStrings(source))));
  check("exact options",source.includes("set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 10000\nset_option maxHeartbeats 4000000"));
  check("exact601 cardinality",core.accepted_count===601&&core.pairs.length===601);
  check("exact601 hash",H.sha256(files["accepted_context/core601.json"])==="20b7afc99831881e0974bd5fd0b35c97ec4f163e80b3bdbc0fc3a3c777b5b014");
  check("original601 authority",review.status==="PASS_ORIGINAL_EVIDENCE_ONLY"&&review.accepted_count===601&&review.outputs["core601.json"].sha256===H.sha256(files["accepted_context/core601.json"]));
  check("thirteen full suppliers",deps.suppliers.length===13);
  for(const d of deps.suppliers){
    const t=core.pairs[d.accepted_order_index],s=files[d.source_path];
    check("source identity "+d.module,H.sha256(s)===d.source_sha256&&H.utf8(s).length===d.source_bytes);
    check("accepted tuple "+d.module,!!t&&t.module===d.module&&t.source_sha256===d.source_sha256&&t.object_sha256===d.accepted_tuple.object_sha256&&JSON.stringify(t.imports)===JSON.stringify(d.accepted_tuple.imports));
    check("source imports "+d.module,JSON.stringify(H.inspectLeanSource(s).imports)===JSON.stringify(t.imports));
    check("authority "+d.module,d.authority_sha256===H.sha256(files["accepted_context/core601.json"])&&d.status==="ACCEPTED_IN_RECOVERED_EXACT601");
  }
  check("twentyseven full API contracts",apis.length===27);
  for(const a of apis){const d=deps.suppliers.find(d=>d.module===a.module);check("API "+a.module+"."+a.name,!!d&&d.source_sha256===a.source_sha256&&files[d.source_path].includes(a.full_text));}
  const fullFrames=apis.find(a=>a.name==="frames").full_text;
  const rows=Array.from(fullFrames.matchAll(/^\s*\{ lowIn :=[^\n]+/gm)).map(x=>x[0].trim().replace(/,$/,""));
  check("full76 table",frames.frame_count===76&&rows.length===76&&frames.rows.length===3);
  for(const f of frames.rows)check("actual frame "+f.index,rows[f.index]===f.text);
  check("phase51 low0 no consumed cell",frames.rows[0].text.includes("lowIn := 0")&&frames.rows[0].text.includes("targetLeft := []"));
  check("phase52 low1 pad2or3",frames.rows[1].text.includes("lowIn := 1")&&frames.rows[1].text.includes("highLeft0 := [2]")&&frames.rows[1].text.includes("highLeft1 := [3]"));
  check("phase53 consumed18 guard0",frames.rows[2].text.includes("targetLeft := [18]")&&frames.rows[2].text.includes("prefix1 := false"));
  const slices={
    "reused actual51 guard":"have hr := phase51_sixteen_reverse_guard A Z h",
    "complete51 terminal":"[13+exitCarry A 0,14,14]",
    "complete52 terminal":"phase52Prefix (Q 52)=Q 53++[10]",
    "complete53 consumed boundary":"[1+exitCarry (Q 53) 0]=18::Q 54",
    "nonempty actual53 suffix":"Q 53=9::S ∧ bounded S ∧ S≠[]",
    "actual suffix reverse1":"exitCarry S.reverse 1=0",
    "variable terminal1or2":"[1+exitCarry S 0]",
    "two exact necessary rows":"(a=3 ∧ c=0 ∧ d=6) ∨ (a=7 ∧ c=1 ∧ d=15)",
    "literal prior result":"Head12CompleteTrace Q ∧ FiftyHeadTrace Q ∧ FiftyOneFiftyThreeTrace Q",
    "prior result retained":"refine ⟨hkeep.1,hkeep.2,?_⟩",
    "actual three edges":"⟨he51,he52,he53⟩",
    "same original Q classification":"FiftyOneHeadRows ((Q 51).headD 0)",
    "empty53 input contradiction":"simpa only [List.reverse_nil,exitCarry] using hAr",
    "empty53 suffix contradiction":"simpa only [hnil,List.reverse_nil,exitCarry] using hs0",
    "empty52 input contradiction":"have hbad : (8:Nat)=9"
  };
  for(const [n,s] of Object.entries(slices))check(n,source.includes(s));
  check("single original Q producer",(source.match(/have hkeep := returning_phase50_head_exclusions Q h/g)||[]).length===1);
  check("no K3 premise or import",!source.includes("hk3")&&!got.imports.some(x=>x.includes("ThreeLater")));
  return {schema:"p196-phase51-53-author-static-validation/v1",status:checks.every(c=>c.pass)?"PASS":"FAIL",check_count:checks.length,checks,execution:"V8_TEXT_HASH_METADATA_ONLY",compiler_calls:0,checker_calls:0,proof_replays:0,object_reads:0,archive_reads:0};
}
