// Static source/metadata review only; no Lean, object, archive, native or scalar-search execution.
function reviewK6(files, input, H) {
  const checks=[];
  const check=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const pin=(s)=>({sha256:H.sha256(s),bytes:H.utf8(s).length,git_blob:H.gitBlobOfText(s,H.utf8)});
  const imports=(s)=>Array.from(s.matchAll(/^import\s+(\S+)\s*$/gm),m=>m[1]);
  const binding=input.author_binding, manifest=JSON.parse(files["manifest.json"]);
  const source=files["RootEightPhaseFortyThreeSixFollowingSources.lean"];
  const deps=JSON.parse(files["dependency_bindings.json"]), core=JSON.parse(files["accepted_context/core583.json"]);
  const original=JSON.parse(files["accepted_context/585/verified_original_record.json"]);
  const published=JSON.parse(files["accepted_context/585/published_verified_originals.json"]);
  const APIs=JSON.parse(files["api_contracts.json"]), macros=JSON.parse(files["private_macro_contracts.json"]);
  const headers=JSON.parse(files["complete_headers.json"]), defs=JSON.parse(files["complete_definitions.json"]);
  const registry=JSON.parse(files["endpoint_registry.json"]), context=JSON.parse(files["author_context.json"]);
  check("actual commit identity",input.actual_commit.sha==="3206e670247055fef2fa68cafbf346fa5189b34f");
  check("actual tree identity",input.actual_commit.tree==="c29afe1fae1965037765ee500874ad26362c9613");
  check("actual sole parent",eq(input.actual_commit.parents,["256eded180010d2cbd3dcd9631d73ca4126a0c06"]));
  check("exact fifty file set",Object.keys(files).length===50 && binding.files.length===50 && input.actual_commit.files.length===50);
  let total=0;
  for(const row of binding.files) {
    const text=files[row.path], p=pin(text), a=input.actual_commit.files.find(x=>x.filename===row.full_path);
    total+=p.bytes;
    check("file pin "+row.path,p.sha256===row.sha256 && p.bytes===row.bytes && p.git_blob===row.git_blob);
    check("actual added path "+row.path,a && a.status==="added" && a.sha===p.git_blob && a.deletions===0);
  }
  check("aggregate bytes",total===689331 && total===binding.total_bytes);
  check("manifest pin",pin(files["manifest.json"]).sha256==="66e9602d9e6717dfb49c3c109cc53f9fd485cf657f76fe1d7acb639c05b76eca" &&
    pin(files["manifest.json"]).git_blob==="42f3892358f823057a5f8d151cefae8c968b8e18");
  check("manifest excludes only self",manifest.files.length===49 && !manifest.files.some(x=>x.path==="manifest.json"));
  for(const r of manifest.files) check("manifest row "+r.path,pin(files[r.path]).sha256===r.sha256 && pin(files[r.path]).bytes===r.bytes);
  check("source SHA/Git/size",eq(pin(source),{
    sha256:"5d5840bdf7575b26c1c2bcbd1407ead4b64d48e8a6fc8c41e1d3ebf543861a05",
    bytes:23562,git_blob:"e3ecbab7ed2301fbd86a9c9b89f2074bd562b8ad"}));
  check("exact direct imports",eq(imports(source),[
    "P196.UniformCapLeftTailDynamics.RootEightPhaseThirtyNineFiveSixSources",
    "P196.UniformCapLeftTailDynamics.RootEightPhaseFortySevenFollowingPorts"
  ]) && eq(imports(source),deps.direct_imports));
  check("registry source exact",registry.source.sha256===pin(source).sha256 && registry.source.bytes===23562 &&
    registry.source.git_blob===pin(source).git_blob);
  const auditNames=Array.from(source.matchAll(/^#print axioms (\S+)$/gm),m=>m[1]);
  check("three exact endpoint audit commands",eq(auditNames,["phase40_phase42_six_tail_complete","phase44_six_tail_complete","returning_phase43_six_following_sources"]));
  check("three registry endpoints",registry.endpoints.length===3 && eq(registry.endpoints.map(x=>x.name.split(".").pop()),auditNames));
  check("all nine theorem headers",Object.keys(headers).length===9 && (source.match(/^(?:private )?theorem /gm)||[]).length===9);
  for(const [name,r] of Object.entries(headers)) check("complete header "+name,source.slice(r.start,r.start+r.header.length)===r.header && r.header.endsWith(":="));
  for(const r of registry.endpoints) check("registry full public header "+r.name,headers[r.name].header===r.header && r.status==="SOURCE_ONLY_NATIVE_PENDING");
  check("seven complete definitions",Object.keys(defs).length===7);
  for(const [name,text] of Object.entries(defs)) check("definition "+name,source.includes(text) && new RegExp("^(?:def|abbrev) "+name+"\\b","m").test(text));
  for(const option of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 10000","set_option maxHeartbeats 4000000"])
    check("fixed option "+option,source.split("\n").includes(option));
  check("bounded namespace is explicit",source.includes("open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge"));
  check("no proof placeholders or extra axioms",!/\b(sorry|admit|native_decide|unsafe)\b/.test(source) && !/^axiom\s/m.test(source));
  check("exact historical core583",core.accepted_count===583 && core.pairs.length===583 &&
    pin(files["accepted_context/core583.json"]).sha256==="71b11dca5d7968a27d092aa8cd5ab9d004a94555f30573c626f36d5bbf5416ed");
  check("no current-core reconstruction",deps.no_current_core_reconstruction===true && context.later_core_not_read_or_reconstructed===true);
  check("separate original585 record exact",eq(original,deps.separate_original585) && eq(original,context.separate_original585));
  const originals=Array.isArray(published)?published:(published.originals||published.verified_originals||published.records);
  check("published585 is actual same record",Array.isArray(originals) && originals.some(x=>eq(x,original)));
  check("published585 body hash",pin(files["accepted_context/585/published_verified_originals.json"]).sha256===deps.original585_authority.verified_originals_sha256);
  check("original585 authority status",original.accepted_number===585 &&
    original.source_sha256==="eb11f6080a3e7e0df11d59a7910170439ee75f8543c1ed3c3c30f5d99e05f401" &&
    original.object_sha256==="8e7bf715c6b993d0f1cf0e18f846dba9f46b902ceba266254bc235fb42a52bde" &&
    original.receipt_sha256==="6966f6073eff9a1ae6a2bff293af5640476c7cf3f469565037d901825f5b6283");
  check("original585 recorded successful stages",eq(original.original_steps.map(x=>[x.name,x.exit_code]),[["compile",0],["official_kernel_replay",0]]));
  check("original585 recorded allowed audits",Object.keys(original.axioms).length===2 &&
    Object.values(original.axioms).every(xs=>xs.every(x=>["propext","Quot.sound","Classical.choice"].includes(x))));
  check("nineteen unique full suppliers",deps.support_sources.length===19 && new Set(deps.support_sources.map(x=>x.module)).size===19);
  const support={};
  for(const r of deps.support_sources) {
    const text=files[r.path], p=pin(text); support[r.module]={row:r,text};
    check("full supplier pin "+r.module,p.sha256===r.sha256 && p.bytes===r.bytes && p.git_blob===r.git_blob);
    check("supplier imports "+r.module,eq(imports(text),r.accepted_tuple.imports));
    if(r.accepted583_ordered_index!==null)
      check("ordered583 tuple "+r.module,eq(core.pairs[r.accepted583_ordered_index],r.accepted_tuple) &&
        r.accepted_tuple.module===r.module && r.accepted_tuple.source_sha256===p.sha256);
    else check("separate585 tuple "+r.module,r.accepted_tuple.module===original.module &&
      r.accepted_tuple.source_sha256===original.source_sha256 && r.accepted_tuple.object_sha256===original.object_sha256 &&
      eq(r.accepted_tuple.imports,original.imports));
  }
  check("all imports have adopted direct authority",deps.direct_imports.every(x=>support[x] && support[x].row.direct_import));
  check("twenty-nine complete API contracts",APIs.length===29);
  for(const r of APIs) {
    const s=support[r.module];
    check("API text "+r.name,s && s.text.includes(r.text) && H.sha256(r.text)===r.sha256 &&
      s.row.sha256===r.source_sha256 && s.row.git_blob===r.source_git_blob);
  }
  check("three full private alias contracts",macros.length===3);
  for(const r of macros) {
    const s=support[r.module], target=support[r.target.module];
    check("macro body "+r.name,s && s.text.includes(r.text) && H.sha256(r.text)===r.sha256 &&
      s.row.sha256===r.source_sha256 && s.row.git_blob===r.source_git_blob);
    check("private target "+r.target.name,target && target.text.includes(r.target.text) &&
      H.sha256(r.target.text)===r.target.sha256 && target.row.sha256===r.target.source_sha256 &&
      target.row.git_blob===r.target.source_git_blob && source.includes(r.name));
  }
  const norm=s=>s.replace(/\s+/g,"");
  const prior=APIs.find(x=>x.name==="returning_phase39_five_six_second_sources").text;
  const oldResult=prior.slice(prior.indexOf("Head12CompleteTrace Q"),prior.lastIndexOf(":=")).trim();
  const next=headers["UniformCapLeftTailDynamics.PhaseFortyThreeSixFollowingSources.returning_phase43_six_following_sources"].header;
  const newResult=next.slice(next.indexOf("Head12CompleteTrace Q"),next.lastIndexOf(":=")).trim();
  check("entire accepted585 conclusion retained as prefix",norm(newResult).startsWith(norm(oldResult)+"∧FiftyHeadTraceQ∧FortySevenPortTraceQ∧SixActualTraceQ"));
  for(const fragment of [
    "(hsix : (Q 37).tail.headD 0=6)",
    "(hp : (Q 39).tail.headD 0=5 ∨ (Q 39).tail.headD 0=6)",
    "(hk6 : (Q 43).tail.headD 0=6)",
    "D=N152CarrySeparation.NeutralRunInverse.aligned P (a/10) 1",
    "phase40AfterThirteen B=C++[10]",
    "phase42AfterFourteen N=L++[4]",
    "sixFollowingResidual M c=W++[16]",
    "exitCarry L.reverse 0=c",
    "(c=1 → exitCarry W.reverse 1=0)",
    "have hUsame : U=U1 := (List.cons.inj (h45.symm.trans h45one)).2",
    "have hFollowing := phase44_six_tail_complete (Q 43).tail U hk6 hKf",
    "have hFollowingActual : SixFollowingSources (6::L) U",
    "aligned U 0 1++[14]",
    "phase46Prefix (N152CarrySeparation.NeutralRunInverse.aligned U 0 1)",
    "have hbad : (9:Nat)=10",
    "have hbad : n::D=[]",
    "have hz : (0:Nat)=1",
    "hprior.2.1,hrowsSaved,h50Saved,hports.2.2,hnew"
  ]) check("reviewed word/port retention "+fragment,source.includes(fragment));
  const actualFields=defs.SixActualTrace.split(":=")[1].split("∧").length;
  check("six literal witnesses and23 actual fields",defs.SixActualTrace.includes("∃ A B C N L U,") && actualFields===23);
  check("actual trace includes both full terminal maps",defs.SixActualTrace.includes("phase40Prefix (2::13::B)=(10::6::C)++[10]") &&
    defs.SixActualTrace.includes("phase42Prefix (1::14::N)=(6::6::L)++[4]"));
  check("actual trace identifies C following outlets",defs.SixActualTrace.includes("exitCarry C.reverse 1=1") &&
    defs.SixActualTrace.includes("exitCarry C 0=1"));
  const history=JSON.parse(files["history/preflight_notes.json"]);
  check("unexecuted author draft preserved",history.status==="UNEXECUTED_AUTHORING_HISTORY" && history.native_failure_claim===false &&
    H.sha256(files["history/unexecuted_partial_authoring_draft.lean.txt"])===history.partial_draft_sha256);
  check("author source remains own-native pending",context.source_native_pending===true && context.root_owns_native===true);
  check("complete readback coverage",input.readbacks.length===50 && new Set(input.readbacks.map(x=>x.path)).size===50);
  check("readbacks all exact",input.readbacks.every(x=>x.exact===true));
  const authorChecks=JSON.parse(files["checks.json"]);
  check("author220 checks retained as distinct evidence",authorChecks.count===220 && authorChecks.failed.length===0);
  return {schema:"p196-independent-source-data-review/v1",
    status:checks.every(x=>x.pass)?"PASS":"FAIL",count:checks.length,
    failed:checks.filter(x=>!x.pass),checks,scope:"Text/hash/API/metadata only; manual mathematical findings are reported separately.",
    compiler_calls:0,checker_calls:0,native_process_calls:0,proof_replays:0,object_reads:0,
    archive_reads:0,scalar_enumeration_calls:0,ref_mutations:0};
}
