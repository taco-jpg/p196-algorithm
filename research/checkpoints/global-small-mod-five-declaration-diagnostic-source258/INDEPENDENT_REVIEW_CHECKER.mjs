function review258Diagnostic(inputs, fingerprint) {
 const checks=[]; const add=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
 const original=inputs.original.text, source=inputs.source.text, delta=JSON.parse(inputs.delta.text), manifest=JSON.parse(inputs.manifest.text), plan=JSON.parse(inputs.plan.text);
 const fixed="P196_GLOBAL_SMALL_MOD_FIVE_258_DECLARATION_PROGRESS.jsonl";
 const pattern=/\n\/- P196_258_PROGRESS_(\d{3}) BEGIN -\/\n(#eval IO\.FS\.withFile [\s\S]*?)\/- P196_258_PROGRESS_\1 END -\/\n/g;
 const blocks=[...source.matchAll(pattern)];
 const grammar=/^#eval IO\.FS\.withFile "P196_GLOBAL_SMALL_MOD_FIVE_258_DECLARATION_PROGRESS\.jsonl" IO\.FS\.Mode\.append fun handle => do\n  handle\.putStrLn ("(?:[^"\\]|\\.)*")\n  handle\.flush\n$/;
 let removed=0, stripped="",cursor=0,totalOutputBytes=0;
 const decoded=[];
 for(let i=0;i<blocks.length;i++){
  const m=blocks[i], body=m[2],g=body.match(grammar);
  let record=null;
  if(g){try {record=JSON.parse(JSON.parse(g[1]));}catch{}}
  const pos=m.index-removed,tag=Number(m[1]);
  const declared=delta.insertions[i];
  const recordExact=record&&Object.keys(record).join(",")==="sequence,phase,declaration"&&record.sequence===i;
  add("fixed-file marker "+i,!!g&&tag===i&&recordExact&&declared&&declared.position===pos&&declared.sequence===i&&declared.phase===record.phase&&declared.declaration===record.declaration&&declared.text===m[0],{original_position:pos,record});
  if(record) totalOutputBytes+=fingerprint(JSON.stringify(record)+"\n").bytes;
  decoded.push({position:pos,record,text:m[0]});
  stripped+=source.slice(cursor,m.index);cursor=m.index+m[0].length;removed+=m[0].length;
 }
 stripped+=source.slice(cursor);
 add("exact 79 uniquely tagged blocks",blocks.length===79&&new Set(blocks.map(m=>m[1])).size===79);
 add("strip recovers whole failed source",stripped===original);
 add("inverse original fingerprint",fingerprint(stripped).git_blob_sha1==="c47386832c71dfdd150e6152fa1e0dfc1ac3efe7");
 add("no unexplained eval commands", (source.match(/^#eval /gm)||[]).length===79 && !(original.match(/^#eval /gm)||[]).length);
 add("source delta fingerprints",JSON.stringify(delta.original)===JSON.stringify(inputs.original.pin)&&JSON.stringify(delta.diagnostic)===JSON.stringify(inputs.source.pin));
 const decls=[...original.matchAll(/^(?:private )?(?:theorem|lemma|def)\s+([A-Za-z0-9_']+)/gm)].map(m=>({name:m[1],start:m.index}));
 const qs=original.indexOf("\n#check ")+1,qe=original.indexOf("\nend P196.Research.OneEightLow111GlobalSmallModFive");
 add("all 38 original declaration names",decls.length===38&&JSON.stringify(decls.map(d=>d.name))===JSON.stringify(inputs.retainedNames));
 add("manifest declaration anchors",JSON.stringify(decls)===JSON.stringify(manifest.declarations));
 for(let i=0;i<decls.length;i++){
  const before=decoded[2*i+1],after=decoded[2*i+2];
  add("whole declaration boundary "+decls[i].name,before?.position===decls[i].start&&after?.position===(decls[i+1]?.start??qs)&&before.record.phase==="BEFORE_DECLARATION"&&after.record.phase==="AFTER_DECLARATION"&&before.record.declaration===decls[i].name&&after.record.declaration===decls[i].name);
 }
 add("marker after sole exact import",/^import OneEightLow111FourLowerFiniteExit\n/.test(original)&&decoded[0].position===original.indexOf("\n")+1&&decoded[0].record.phase==="AFTER_IMPORTS");
 add("complete query boundaries",decoded[77].position===qs&&decoded[78].position===qe&&decoded[77].record.phase==="BEFORE_QUERIES"&&decoded[78].record.phase==="AFTER_QUERIES");
 const queries=t=>t.split("\n").filter(l=>/^#(?:check |print axioms )/.test(l));
 add("all eight original queries exact",queries(original).length===8&&JSON.stringify(queries(original))===JSON.stringify(queries(source)));
 const options=t=>t.split("\n").filter(l=>l.startsWith("set_option "));
 add("all options unchanged; synchronous elaboration",JSON.stringify(options(original))===JSON.stringify(options(source))&&options(source).includes("set_option Elab.async false"));
 add("expected records equal independent extraction",JSON.stringify(decoded.map(x=>x.record))===JSON.stringify(manifest.expected_records)&&manifest.records===79);
 add("fixed manifest filename",manifest.marker_file===fixed&&plan.marker_file===fixed);
 let forward="",at=0;
 for(const x of decoded){forward+=original.slice(at,x.position)+x.text;at=x.position;}
 forward+=original.slice(at);
 add("independent forward assembly exact",forward===source);
 const prior=inputs.syntax.text.match(/\n\/- P196_231_PROGRESS_000 BEGIN -\/\n([\s\S]*?)\/- P196_231_PROGRESS_000 END -\/\n/);
 const skeleton=s=>s.replace(/"P196_[^"]+\.jsonl"/,'"FIXED_PROGRESS_FILE"').replace(/handle\.putStrLn "(?:[^"\\]|\\.)*"/,"handle.putStrLn FIXED_JSON_RECORD");
 add("prior actual marker IO skeleton exact",!!prior&&skeleton(prior[1])===skeleton(blocks[0][2]));
 add("single cumulative 120-second plan",plan.single_compile===true&&plan.one_cumulative_compile_seconds===120&&plan.per_declaration_budget===false);
 add("unchanged wrapper memory reserve plan",plan.wrapper_seconds===750&&plan.final_reserve_seconds===30&&plan.memory_bytes===8589934592);
 add("zero admission quarantine no replay or audit",plan.admission_permanently_zero===true&&plan.all_generated_objects_quarantined===true&&plan.default_replay===false&&plan.literal_audit_run===false);
 add("fresh absent marker file prerequisite",/fresh run directory/.test(plan.marker_precondition)&&/absent or freshly empty/.test(plan.marker_precondition));
 add("runtime controller authority unset",plan.runtime_authority===null&&plan.controller_approval===null);
 add("full literal audit unchanged and unselected",JSON.stringify(plan.unchanged_unselected_full_audit)===JSON.stringify(inputs.audit.pin));
 const index=JSON.parse(inputs.index.text),carrier=JSON.parse(inputs.carrier.text);
 for(const m of carrier.members){
  const held=inputs.bySha[m.pin.git_blob_sha1];
  add("current carrier body "+m.path,held?.text===m.text&&JSON.stringify(fingerprint(m.text))===JSON.stringify(m.pin)&&index.members.some(x=>x.path===m.path&&JSON.stringify(x.pin)===JSON.stringify(m.pin)));
 }
 for(const m of index.members){
  const held=inputs.bySha[m.pin.git_blob_sha1];
  add("direct origin "+m.path,held&&JSON.stringify(held.pin)===JSON.stringify(m.pin)&&m.origin.kind==="standalone_git_blob"&&m.origin.blob===m.pin.git_blob_sha1);
 }
 return {checks,pass:checks.every(x=>x.pass),marker_records:decoded.map(x=>x.record),marker_output_bytes_for_one_fresh_compile:totalOutputBytes,statement_or_proof_rechecks:0};
}
