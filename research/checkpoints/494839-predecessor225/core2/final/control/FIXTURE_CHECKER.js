function checkCore97Fixed38(bundle,H) {
 const records=[],eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const check=(id,pass,evidence)=>{records.push({id,pass:!!pass,evidence});if(!pass)throw Error("STATIC_CHECK_FAILED:"+id);};
 const pin=(id,o)=>check(id,eq(H.pin(o.text),o.pin),o.pin);
 for(const [k,o]of Object.entries(bundle.documents))pin("document:"+k,o);
 const source=bundle.documents.source.text,baseline=bundle.documents.baseline.text;
 let current=baseline;
 for(const [i,e]of bundle.inverse.regions.entries()){
  check("forward-unique:"+i,current.split(e.before).length===2,e.label);
  check("forward-before-pin:"+i,eq(H.pin(e.before),e.before_pin),e.before_pin);
  check("forward-after-pin:"+i,eq(H.pin(e.after),e.after_pin),e.after_pin);
  current=current.replace(e.before,e.after);
 }
 check("whole-forward",current===source,H.pin(current));
 for(const [i,e]of bundle.inverse.regions.toReversed().entries()){
  check("reverse-unique:"+i,current.split(e.after).length===2,e.label);
  current=current.replace(e.after,e.before);
 }
 check("whole-reverse",current===baseline,H.pin(current));
 check("exact-eight-regions",bundle.inverse.regions.length===8,8);
 check("source-reconstruct",bundle.api.header+bundle.api.own.map(x=>x.full).join("")+bundle.api.tail===source,true);
 const sourceBytes=H.utf8(source),controllerBytes=H.utf8(bundle.documents.controller.text);
 for(const [i,r]of bundle.api.own.entries()){
  check("own-reconstruct:"+i,r.signature+r.separator+r.body===r.full,r.name);
  check("own-full-pin:"+i,eq(H.pin(r.full),r.full_pin),r.full_pin);
  check("own-type-pin:"+i,eq(H.pin(r.signature),r.signature_pin),r.signature_pin);
  check("own-body-pin:"+i,eq(H.pin(r.body),r.body_pin),r.body_pin);
  check("own-source-span:"+i,eq(Array.from(sourceBytes.slice(r.span.start_byte,r.span.end_byte)),Array.from(H.utf8(r.full))),r.span);
 }
 for(const [i,r]of bundle.api.called.entries()){
  check("called-full-pin:"+i,eq(H.pin(r.full),r.full_pin),r.name);
  check("called-source-span:"+i,eq(Array.from(controllerBytes.slice(r.span.start_byte,r.span.end_byte)),Array.from(H.utf8(r.full))),r.span);
  check("called-author-api:"+i,bundle.controllerApi.definitions.some(x=>x.name===r.name&&x.complete_source===r.full),r.name);
 }
 const ids=[...source.matchAll(/^    def test_(\d+)_/gm)].map(x=>Number(x[1]));
 check("exact38ids",eq(ids,Array.from({length:38},(_,i)=>i+1)),ids);
 check("fixed-count",source.includes("EXPECTED_TESTS = 38\n"),38);
 const byid=rows=>new Map(rows.filter(r=>r.name.startsWith("test_")).map(r=>[Number(r.name.slice(5,7)),r]));
 const old=byid(bundle.priorOwn),now=byid(bundle.api.own),changed=[10,12,21,32,35];
 for(let i=1;i<=37;i++)check("prior-case:"+i,changed.includes(i)?old.get(i).full!==now.get(i).full:old.get(i).full===now.get(i).full,changed.includes(i)?"scope/print/marker adaptation":"byte-identical");
 for(const n of ["setUp","tearDown","make_tar","tar_records","activation","prior_official_metadata","current_official_metadata","main"]){
  check("unchanged-helper:"+n,bundle.priorOwn.find(x=>x.name===n).full===bundle.api.own.find(x=>x.name===n).full,n);
 }
 for(const n of [6,18,36,37])check("preserved-regression:"+n,now.get(n).full===old.get(n).full,now.get(n).name);
 const m=bundle.restoration;
 check("scope-2-45-37-8-47-4",eq([m.subjects.length,m.scope.original_dependencies,m.foundation_bundle.selected.length,m.original_objects.length,m.scope.total_modules,m.subjects.reduce((a,x)=>a+x.axiom_commands.length,0)],[2,45,37,8,47,4]),m.scope);
 check("current38-restoration",m.required_synthetic_cases===38,m.required_synthetic_cases);
 check("exact-subjects",eq(m.subjects.map(x=>x.module),["P196.W20ScalarT240.Terminal22Selected16Remaining97LateDefs","P196.W20ScalarT240.Terminal22Selected16Remaining97LateConsumer"]),true);
 check("defs-then-consumer",eq(m.imports[m.subjects[1].module],[m.subjects[0].module]),true);
 check("first-invocations",m.subjects.every(x=>x.prior_status==="NOT_INVOKED"),true);
 for(const row of m.subjects)for(const n of row.axiom_commands)check("print-fixture:"+n,now.get(21).full.includes('"'+n+'"'),n);
 check("foundation-progress37",now.get(12).full.includes('EXACT_37_ORIGINALS_RESTORED')&&bundle.documents.controller.text.includes('progress.update(status="EXACT_37_ORIGINALS_RESTORED", selected_objects=37)'),true);
 check("no-first-row-forward-assumption",!now.get(10).full.includes('manifest["original_objects"][0]')&&now.get(10).full.includes('if row["module"] == "P196.W20ScalarT240.ActualPrefixForward"'),true);
 check("current-marker",now.get(35).full.includes("P196_REMAINING97_CORE_TWO_RETAINED_BEGIN_BASE64=")&&now.get(35).full.includes("p196-remaining97-core-two-retained-text-parts-v1"),true);
 const c38=now.get(38).full;
 for(const name of ["authenticate_core97_additions","authenticate_core97_originals"])
  check("actual-new-api:"+name,c38.includes("C."+name)&&bundle.api.called.some(x=>x.name===name),true);
 for(const name of ["git_blob","api_json","run_process","download_toolchain","decode_object","bounded_gzip","copy_original","restore_foundation"])
  check("denied-io:"+name,c38.includes('mock.patch.object(C, "'+name+'", side_effect=denied)'),true);
 for(const [owner,name]of [["C.urllib.request","urlopen"],["C.subprocess","Popen"],["C.subprocess","run"],["C.gzip","decompress"],["C.tarfile","open"],["C.zipfile","ZipFile"]])
  check("denied-external:"+owner+"."+name,c38.includes('mock.patch.object('+owner+', "'+name+'", side_effect=denied)'),true);
 check("not-swallowed",c38.includes("operation.assert_not_called()")&&c38.includes('denied = AssertionError(')&&c38.includes("with self.assertRaises(error):"),true);
 check("inputs-not-mutated",c38.includes("self.assertEqual(values, before)"),true);
 check("no-raw-written",c38.includes('output.rglob("*.olean")')&&c38.includes('output.rglob("*.gz")'),true);
 check("wrapper-exact-historical-projection",c38.includes('expected["original_objects"] = list(values["manifest"]["original_objects"]) +')&&c38.includes('values["selection"]["metadata_only_rows"]')&&c38.includes('inherited_auth.assert_called_once()'),true);
 check("failed-canonical-receipt-absent",c38.includes("self.assertFalse(receipt_path.exists())"),true);
 check("full-metadata-retention",c38.includes('set(names) | {api_name}')&&c38.includes('self.assertEqual((retained / name).read_bytes(), data)'),true);
 check("pin-and-missing-tests",c38.includes('core97_exact_file_pin=name')&&c38.includes('core97_required_file=name'),true);
 check("exact12metadata",Object.keys(bundle.metadata).length===13,13);
 for(const [name,o]of Object.entries(bundle.metadata)){
  pin("metadata:"+name,o);
  check("metadata-stage:"+name,c38.includes(name)||name==="CORE97_ADDITIONAL_ORIGINALS_API.json",name);
 }
 for(const item of bundle.repinDependencies)check("acyclic-repin:"+item.name,item.forward_references.length===0,item.forward_references);
 const mut=[...c38.matchAll(/^\s*"([^"]+)": \("([^"]+\.json)", \((.*?)\),/gm)];
 for(const x of mut){
  const tokens=[...x[3].matchAll(/"([^"]+)"|\b(\d+)\b/g)].map(m=>m[1]??Number(m[2]));
  let obj=bundle.metadata[x[2]].value;
  for(const p of tokens){check("metadata-path:"+x[1]+":"+String(p),obj!==null&&typeof obj==="object"&&p in obj,p);obj=obj[p];}
 }
 check("all-document-variants52",mut.length===52,mut.length);
 check("raw-pending-receipt",c38.includes('receipt["raw_decode_and_identity_verification"], "REQUIRED_BEFORE_INSTALL"')&&c38.includes('current["historical_only_payloads_restored"], False'),true);
 check("explicit-15-outcomes",c38.includes('{"pass": 6, "failed": 2, "blocked": 7}'),true);
 check("subset2-and-current5",c38.includes('receipt["selected_originals"], 2')&&c38.includes('current["selected_originals"], 5'),true);
 check("no-current-fixture-execution",bundle.authorActionCounts.fixture===0&&bundle.authorActionCounts.pythonAST===0&&bundle.authorActionCounts.native===0,true);
 return{schema:"p196-core97-fixed38-source-static-comparison-v1",status:"PASS",checks:records.length,failures:0,records,source:bundle.documents.source.pin,controller:bundle.documents.controller.pin,qualification:"Source/string/schema/byte checks only; no Python parser, fixture, controller or native invocation.",action_counts:bundle.authorActionCounts};
}
