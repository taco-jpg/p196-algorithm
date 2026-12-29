return function(H,sourceText,indexText){
 const S=JSON.parse(sourceText),I=JSON.parse(indexText),checks=[];
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const pinEq=(a,b)=>a&&b&&["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
 const check=(name,ok,detail=null)=>{checks.push({name,passed:!!ok,detail});};
 const records=new Map(S.records.map(r=>[r.path,r]));
 const text=p=>records.get(p).complete_utf8,parse=p=>JSON.parse(text(p));
 check("SOURCE identity",pinEq(H.pin(sourceText),I.source));
 check("sixteen unique complete records",S.records.length===16&&records.size===16);
 check("INDEX same sixteen records",I.records.length===16);
 for(const r of S.records){
  const actual=H.pin(r.complete_utf8),ir=I.records.find(x=>x.path===r.path);
  check("complete record "+r.path,pinEq(actual,r),actual);
  check("indexed record "+r.path,pinEq(r,ir));
 }
 const manifest=parse("probe/source-manifest.json"),contract=parse("probe/contract.json"),recipe=parse("probe/recipe.json"),context=parse("probe/context.json");
 for(const [path,id]of Object.entries(manifest.executable_files)){
  check("manifest executable "+path,pinEq(id,H.pin(text("probe/"+path))));
  check("ordinary source mode "+path,id.filesystem_mode===420);
 }
 for(const [key,path]of Object.entries({context:"probe/context.json",contract:"probe/contract.json",recipe:"probe/recipe.json",source_correspondence:"evidence/whole-additive-correspondence.json",author_source_checks:"evidence/author-source-checks.json",static_checker:"author/source-checker.js",current_worker_packet:"retained/current-worker.packet.json",selected_C45:"retained/C45-inert-component.json"}))
  check("manifest complete binding "+key,pinEq(manifest[key],H.pin(text(path))));
 const W=parse("retained/current-worker.packet.json");
 for(const r of W.records)check("retained whole worker record "+r.path,pinEq(r,H.pin(r.complete_utf8)));
 check("exact retained parser",text("probe/inputs/parser/maintenance_preservation_map.py")===W.records.find(r=>r.path==="donor/maintenance_preservation_map.py").complete_utf8);
 check("unchanged production worker",pinEq(H.pin(W.records.find(r=>r.path==="account_union.py").complete_utf8),manifest.unchanged_worker));
 const corr=parse("evidence/whole-additive-correspondence.json");
 check("two additive pairs",corr.pair_count===2&&corr.pairs.length===2&&corr.forward_spans===2&&corr.inverse_spans===2);
 check("production worker is literal",pinEq(corr.production_before,corr.production_after)&&pinEq(corr.production_before,manifest.unchanged_worker));
 for(const p of corr.pairs){
  check("pair before "+p.path,p.before.complete_utf8===""&&pinEq(H.pin(p.before.complete_utf8),p.before.identity));
  check("pair after "+p.path,p.after.complete_utf8===text("probe/"+p.path)&&pinEq(H.pin(p.after.complete_utf8),p.after.identity));
  check("whole forward "+p.path,p.forward.length===1&&p.forward[0].offset===0&&p.forward[0].before===""&&p.forward[0].after===p.after.complete_utf8);
  check("whole inverse "+p.path,p.inverse.length===1&&p.inverse[0].offset===0&&p.inverse[0].before===p.after.complete_utf8&&p.inverse[0].after==="");
 }
 const probe=text("probe/probe_archival_owners.py"),tests=text("probe/test_archival_owner_probe.py");
 const methods=[...tests.matchAll(/^    def (test_[A-Za-z0-9_]+)\(self\):/gm)].map(m=>m[1]);
 check("eleven unique owned fixture methods",methods.length===11&&new Set(methods).size===11,methods);
 check("fixed production map identity",probe.includes(manifest.fixed_input.git_blob)&&probe.includes(manifest.fixed_input.sha256)&&probe.includes(String(manifest.fixed_input.bytes)));
 check("CLI fixed map, no selector override",probe.includes("result = inspect_map(map_raw, parser, MAP_PIN)")&&[...probe.matchAll(/cli.add_argument\("([^"]+)"/g)].map(m=>m[1]).join(",")==="--map,--parser,--output");
 check("probe no subprocess or network imports",!/^\s*(?:import|from)\s+(?:subprocess|socket|urllib|requests|http|httpx)\b/m.test(probe));
 for(const marker of ["os.O_RDONLY | os.O_NOFOLLOW","first.st_nlink == 1","os.O_EXCL | os.O_NOFOLLOW","need(actual_pin == expected_pin","owner_uniqueness_inferred\": False","map_mutated\": False","Duplicate selected or scanned JSON key","Matching complete raw row exceeds","Matching complete encoded row exceeds","Complete result envelope exceeds","matched_rows\": None, \"absence_observations\": None"])
  check("source guard "+marker,probe.includes(marker));
 check("two complete parser scans",(probe.match(/for event in parser.events\(raw\):/g)||[]).length===2);
 check("probe exact output and stream caps",contract.proposal_resources.stream_acceptance_bytes_each===1048576&&contract.finite_selection.result_json_maximum_bytes===1048576&&contract.finite_selection.selected_row_maximum===128);
 check("read-only map execution",contract.permitted_probe_io.map_mutation===false&&contract.permitted_probe_io.accounting_worker_invocations===0&&contract.permitted_probe_io.native_invocations===0);
 check("actual execution is not claimed",contract.actual_fixture_results===null&&contract.acceptance.actual_owner_rows===null&&manifest.validation.actual_python===null&&manifest.validation.actual_rows===null);
 check("fresh authority is unresolved",Object.values(contract.authority).every(x=>x===null));
 check("recipe map binding",pinEq(recipe.materialization.map_identity,contract.fixed_map)&&recipe.materialization.source_cut_commit===context.source_cut.commit);
 check("inert C45 retained",context.C45_role.includes("Inert")&&context.strict_worker_successor===null);
 return {schema:"p196.root-owner-probe-source-checks.v1",source:H.pin(sourceText),index:H.pin(indexText),checks,passed:checks.filter(x=>x.passed).length,failed:checks.filter(x=>!x.passed),qualified_scope:"Independent static identities, correspondence and source inspection. Python and actual original-map rows remain unexecuted and unobserved.",actual_python:null,actual_owner_rows:null};
}