function validateAuthorData(files, expected) {
  const checks=[];
  function check(name,ok,detail){checks.push({name,pass:!!ok,...(detail===undefined?{}:{detail})});}
  const source=files[expected.source.path];
  const sb=JSON.parse(files["input_bindings.json"]);
  const hdr=JSON.parse(files["complete_headers.json"]);
  const registry=JSON.parse(files["endpoint_registry.json"]);
  const apis=JSON.parse(files["api_contracts.json"]);
  const core=JSON.parse(files["accepted_context/core583.json"]);
  const originals=JSON.parse(files["accepted_context/verified584_585_586.json"]);
  const rows=new Map(core.pairs.map(x=>[x.module,x]));
  for(const r of originals)rows.set(r.module,r);
  for(const pin of expected.files){
    const t=files[pin.path];
    check("exact UTF8 bytes: "+pin.path,typeof t==="string"&&utf8(t).length===pin.bytes);
    check("exact SHA256: "+pin.path,typeof t==="string"&&sha256(t)===pin.sha256);
    check("exact Git blob: "+pin.path,typeof t==="string"&&gitBlobOfText(t,utf8)===pin.git_blob);
  }
  check("subject SHA",sha256(source)===expected.source.sha256);
  check("subject UTF8",utf8(source).length===expected.source.bytes);
  check("historical583 remains583",core.pairs.length===583);
  check("later metadata uses genuine584/585/586",JSON.stringify(originals.map(x=>x.accepted_number))==="[584,585,586]");
  check("no duplicate authority module",rows.size===586);
  check("five expected audits",registry.endpoints.length===5);
  check("five public theorem declarations",(source.match(/^theorem /gm)||[]).length===5);
  check("ten private theorem declarations",(source.match(/^private theorem /gm)||[]).length===10);
  check("fifteen complete theorem headers",hdr.declarations.length===15);
  check("thirty-four source API contracts",apis.contracts.length===34);
  check("nineteen complete support sources",sb.support_sources.length===19);
  check("eighteen accepted and one pending source",sb.accepted_support_count===18&&sb.pending_support_count===1);
  const imports=[...source.matchAll(/^import (\S+)$/gm)].map(x=>x[1]);
  check("exact direct imports",JSON.stringify(imports)===JSON.stringify(expected.imports));
  check("registry source pin",registry.source_sha256===expected.source.sha256&&registry.source_utf8_bytes===expected.source.bytes);
  for(const e of registry.endpoints)check("audit declaration: "+e,source.includes("#print axioms "+e.split(".").at(-1)+"\n"));
  for(const h of hdr.declarations)check("full declaration header: "+h.name,source.slice(h.start,h.start+h.header.length)===h.header);
  for(const r of sb.support_sources){
    const t=files[r.path], actual=rows.get(r.module);
    check("support full text pin: "+r.module,sha256(t)===r.sha256&&utf8(t).length===r.bytes&&gitBlobOfText(t,utf8)===r.git_blob);
    if(r.status==="ACCEPTED_ORIGINAL_METADATA_ADOPTED"){
      check("accepted source/object/import tuple: "+r.module,!!actual&&actual.source_sha256===r.sha256&&actual.object_sha256===r.object_sha256&&JSON.stringify(actual.imports)===JSON.stringify(r.imports));
    }else{
      check("pending a84b has no fabricated object",r.module.endsWith(".RootEightPhaseFortyThreeFiveZeroSources")&&!Object.hasOwn(r,"object_sha256")&&r.status==="SOURCE_REVIEWED_NATIVE_PENDING");
    }
  }
  for(const a of apis.contracts){
    const t=files[a.path];
    check("exact API header: "+a.module+"."+a.name,t.includes(a.header));
    if(a.complete_declaration)check("exact full API definition/body: "+a.module+"."+a.name,t.includes(a.complete_declaration));
  }
  for(const option of [
    "set_option autoImplicit false","set_option Elab.async false",
    "set_option maxRecDepth 10000","set_option maxHeartbeats 4000000"
  ])check(option,source.includes(option+"\n"));
  check("bounded namespace is explicit",source.includes("open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge\n"));
  check("no proof placeholders or native decision bypass",!/\b(sorry|admit|unsafe|native_decide|by_contra)\b/.test(source));
  check("no new axiom declaration",!/^\s*axiom\s/m.test(source));
  const d=JSON.parse(files["history/normalization_delta.json"]);
  let inverse=source;for(const [before,after]of d.changes){check("one preventive normalization occurrence",inverse.split(after).length===2);inverse=inverse.replace(after,before);}
  check("exact inverse to preserved unexecuted draft",inverse===files["history/RootEightPhaseFortyThreeFiveZeroRefinement_draft_v1.lean.txt"]);
  check("draft hash preserved",sha256(inverse)===d.original&&sha256(source)===d.current);
  for(const h of hdr.declarations)check("unchanged draft theorem header: "+h.name,inverse.includes(h.header));
  const priorPrefix="Head12CompleteTrace Q ∧ FiftyHeadTrace Q ∧ FortySevenPortTrace Q ∧ FortyThreeSixSourceTrace Q ∧ FortyThreeFiveZeroTrace Q";
  check("all five old predicates preserved",source.replace(/\s+/g," ").includes(priorPrefix));
  check("original phase12 terminal2 premise retained",source.includes("(hrow12 : Q 12=P++[2])"));
  check("actual phase33 second9 premise retained",source.includes("(h9 : (Q 33).tail.headD 0=9)"));
  check("complete prior continuation returned",source.includes("SecondNineContinuationTrace Q ∧ FiveZeroRefinedTrace Q"));
  check("actual C identity retained",source.includes("C=(Q 41).tail.tail"));
  check("literal actual L retained",source.includes("Q 43=6::5::(Q 43).tail.tail"));
  check("complete terminal10 retained",source.includes("phase40Prefix (2::13::B)=(10::6::C)++[10]"));
  check("complete terminal4 retained",source.includes("phase42Prefix (1::13::N)=(6::5::(Q 43).tail.tail)++[4]"));
  check("actual C reverse1 zero retained",source.includes("bounded N ∧ exitCarry C.reverse 1=0"));
  check("actual N reverse0 in rows",source.includes("(N.headD 0) (exitCarry N.reverse 0) ((Q 43).tail.tail.headD 0)"));
  check("same U producer used",source.includes("have hsame : U1=U := (List.cons.inj (h45p.symm.trans h45)).2"));
  check("complete phase44 terminal16 retained",source.includes("(N152CarrySeparation.NeutralRunInverse.aligned (Q 43).tail.tail 0 0)=W++[16]"));
  check("complete phase46 inner terminal14 retained",source.includes("Q 46=N152CarrySeparation.NeutralRunInverse.aligned U 0 1++[14]"));
  check("literal actual Q48 retained",source.includes("Q 48=N152CarrySeparation.NeutralRunInverse.aligned (Q 47) 1 1"));
  check("complete actual phase48 terminal4 retained",source.includes("phase48Prefix (Q 48)=Q 49++[4]"));
  check("actual head4 following port retained",source.includes("((Q 49).headD 0=4 → exitCarry (Q 49).tail.reverse 0=1)"));
  const con=source.match(/exact ⟨B,C,N,U,W,([\s\S]*?)⟩/);
  check("five witnesses and thirty word fields",!!con&&("B,C,N,U,W,"+con[1]).split(",").length===35);
  const author=JSON.parse(files["author_review.json"]);
  check("constructor mapping has thirty fields",author.new_word_constructor_fields.length===30);
  check("author status is not independent peer or native acceptance",author.status==="AUTHOR_FULL_SOURCE_RECHECK_NATIVE_PENDING"&&author.independent_peer==="REQUESTED_ROOT_OWNER"&&author.native_gate==="NOT_EXECUTED");
  check("all prohibited runtime/action counters zero",Object.values(author.calls).every(x=>x===0));
  return {schema:"p196-author-source-data-validation/v1",status:checks.every(x=>x.pass)?"PASS_STATIC_DATA_ONLY":"FAIL_STATIC_DATA_ONLY",subject:expected.source,checks:checks.length,failed:checks.filter(x=>!x.pass),results:checks,semantic_proof_execution:false,compiler_calls:0,checker_calls:0,object_reads:0,archive_reads:0,scalar_enumeration_calls:0};
}
