function reviewNative7Restoration(input, H) {
  const checks=[];
  function ok(name, pass, details) {checks.push({name,pass:!!pass,...(details||{})});if(!pass)throw new Error(name);}
  const clone=x=>JSON.parse(JSON.stringify(x));
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const pin=x=>({git_blob:x.git_blob,bytes:x.bytes,sha256:x.sha256});
  const R=input.current.value,B=input.baseline.value,O=input.old.value,A=input.basis.value,
    I=input.inventory.value,IX=input.index.value,OX=input.old_index.value,
    M=input.manifest.value,C=input.correction.value,D=input.inverse.value;
  for(const [sha,record] of Object.entries(input.blobs))ok("full text "+sha,eq(H.pin(record.text),record.pin));
  ok("current manifest pin",eq(M.restoration,input.current.pin));
  ok("index99",IX.file_count===99&&IX.files.length===99);
  ok("99 unique paths",new Set(IX.files.map(x=>x.path)).size===99);
  const paths=Object.fromEntries(IX.files.map(x=>[x.path,x]));
  for(const row of IX.files)ok("indexed "+row.path,row.mode==="100644"&&!!input.blobs[row.git_blob]&&eq(pin(row),input.blobs[row.git_blob].pin));
  ok("manifest98",M.files.length===98&&M.counts.files===98);
  for(const row of M.files)ok("manifest-index "+row.path,!!paths[row.path]&&eq(pin(row),pin(paths[row.path])));
  ok("manifest indexed",eq(pin(paths["MANIFEST.json"]),input.manifest.pin));
  ok("old48",OX.files.length===48);
  for(const row of OX.files)ok("whole historical alias "+row.path,
    !!paths["history/before-flat-review-pins/"+row.path]&&eq(pin(row),pin(paths["history/before-flat-review-pins/"+row.path])));
  ok("old index alias",eq(pin(paths["history/before-flat-review-pins/INDEX.json"]),input.old_index.pin));
  ok("old handoff alias",eq(pin(paths["history/before-flat-review-pins/HANDOFF.json"]),input.old_handoff.pin));
  function parent(v,p){const keys=p.slice(1).split("/").map(x=>x.replace(/~1/g,"/").replace(/~0/g,"~"));let q=v;for(const k of keys.slice(0,-1))q=q[k];return[q,keys[keys.length-1]];}
  let f=clone(B);
  ok("20 operations",D.operations.length===20&&D.operation_count===20);
  for(const op of D.operations){const[q,k]=parent(f,op.path);ok("forward preimage "+op.path,op.op==="add"?!Object.prototype.hasOwnProperty.call(q,k):eq(q[k],op.before));q[k]=clone(op.after);}
  ok("complete forward bytes",JSON.stringify(f,null,2)+"\n"===input.current.text);
  let back=clone(R);
  for(const op of D.operations.slice().reverse()){const[q,k]=parent(back,op.path);ok("inverse preimage "+op.path,eq(q[k],op.after));if(op.op==="add")delete q[k];else q[k]=clone(op.before);}
  ok("complete inverse bytes",JSON.stringify(back,null,2)+"\n"===input.baseline.text);
  ok("single field correction",C.operations.length===1&&C.operations[0].path==="/source_reviews");
  let oldAgain=clone(R);oldAgain.source_reviews=clone(C.operations[0].before);
  ok("one field inverse bytes",JSON.stringify(oldAgain,null,2)+"\n"===input.old.text);
  let newAgain=clone(O);newAgain.source_reviews=clone(C.operations[0].after);
  ok("one field forward bytes",JSON.stringify(newAgain,null,2)+"\n"===input.current.text);
  for(const key of ["limits","prior_official","official_success_authentication_basis"])
    ok("complete inherited "+key,eq(R[key],B[key]));
  ok("basis history unchanged",eq(R.prior_official,A.prior_official));
  ok("basis pin",eq(R.official_success_authentication_basis,input.basis.pin));
  const rf=clone(R.foundation_bundle),bf=clone(B.foundation_bundle);delete rf.selected;delete bf.selected;
  ok("foundation transport and all bounds exact",eq(rf,bf));
  ok("source only readiness",R.ready===false&&R.qualification.ready===false);
  const originals=[...R.foundation_bundle.selected,...R.original_objects];
  const originalBy=Object.fromEntries(originals.map(x=>[x.module,x]));
  const basisBy=Object.fromEntries([...A.foundation_bundle.selected,...A.original_objects].map(x=>[x.module,x]));
  const std="P196.W20ScalarT240.ClockZeroThreeRowCellFinite";
  ok("50 foundations",R.foundation_bundle.selected.length===50);
  ok("37 research originals",R.original_objects.length===37);
  ok("87 unique originals",originals.length===87&&Object.keys(originalBy).length===87);
  ok("inventory87",I.original_records.length===87);
  for(const item of I.original_records){
    ok("inventory complete original "+item.module,eq(item.record,originalBy[item.module]));
    ok("original import list "+item.module,eq(item.imports,R.imports[item.module]));
    if(item.module!==std)ok("basis complete original "+item.module,eq(item.record,basisBy[item.module]));
  }
  ok("86 retained graph originals",input.old_graph.original_records.length===86);
  const invBy=Object.fromEntries(I.original_records.map(x=>[x.module,x]));
  for(const item of input.old_graph.original_records){
    ok("old86 record "+item.module,eq(item.record,invBy[item.module].record));
    ok("old86 imports "+item.module,eq(item.imports,invBy[item.module].imports));
  }
  ok("full source inventory subjects",eq(R.subjects,I.subjects));
  ok("full source inventory imports",eq(R.imports,I.imports));
  ok("scope invariant",eq(R.scope,I.scope)&&eq([R.scope.subjects,R.scope.original_dependencies,R.scope.accepted191_dependencies,R.scope.other_original_dependencies,R.scope.total_modules,R.scope.new_source_axiom_commands],[7,87,50,37,94,16]));
  const expectedModules=[
    "P196.W20ScalarT240.Terminal21TenOneSixNinePreimageFinite",
    "P196.W20ScalarT240.Terminal17ResidualPrefixWitnesses",
    "P196.W20ScalarT240.MovingBoundaryCompatibility",
    "P196.W20ScalarT240.ClockOneBoundaryCompatibility",
    "P196.W20ScalarT240.CarryTaggedPrefixTransport",
    "P196.W20ScalarT240.ClockZeroThreeRowBoundaryCompatibility",
    "P196.W20ScalarT240.TwoStepCarryTaggedPrefixTransport"];
  ok("seven exact order",eq(R.subjects.map(x=>x.module),expectedModules));
  ok("16 prints",R.subjects.reduce((a,x)=>a+x.axiom_commands.length,0)===16);
  const subjectSet=new Set(expectedModules),active103=new Set(B.subjects.map(x=>x.module));
  for(const s of R.subjects){
    const text=input.blobs[s.source.git_blob].text;
    ok("current source identity "+s.module,eq(H.pin(text),s.source));
    ok("not invoked "+s.module,s.prior_status==="NOT_INVOKED");
    ok("not old or active103 "+s.module,!originalBy[s.module]&&!active103.has(s.module));
    const imports=[...text.matchAll(/^import\s+(\S+)/gm)].map(m=>m[1]);
    ok("literal imports "+s.module,eq(imports,s.imports)&&eq(imports,R.imports[s.module]));
    let ns=[];const commands=[];
    for(const line of text.split("\n")){
      let m=/^namespace\s+(\S+)/.exec(line);if(m){ns.push(m[1]);continue;}
      m=/^end(?:\s+(\S+))?\s*$/.exec(line);if(m){ns.pop();continue;}
      m=/^#print axioms\s+(\S+)/.exec(line);if(m)commands.push(m[1].startsWith("W20ScalarT240.")?m[1]:ns.join(".")+"."+m[1]);
    }
    ok("all literal print names "+s.module,eq(commands,s.axiom_commands));
    const read=input.committed_reads.find(x=>x.module===s.module);
    ok("committed source "+s.module,!!read&&read.full_committed_text_readback&&read.commit===R.source_checkpoint&&read.path===s.committed_source.path&&eq(read.pin,s.source));
    ok("source peer full record "+s.module,input.blobs[s.source_peer.git_blob].text.includes(s.source.git_blob));
  }
  const reached=new Set(),active=new Set(),order=[];
  function visit(m){if(R.external.includes(m))return;ok("graph member "+m,Object.prototype.hasOwnProperty.call(R.imports,m));if(reached.has(m))return;ok("acyclic "+m,!active.has(m));active.add(m);for(const dep of R.imports[m])visit(dep);active.delete(m);reached.add(m);order.push(m);}
  for(const m of expectedModules)visit(m);
  ok("exact94 closure",reached.size===94&&Object.keys(R.imports).length===94);
  ok("closure is87 plus7",eq([...reached].sort(),[...Object.keys(originalBy),...expectedModules].sort()));
  for(const m of order)for(const dep of R.imports[m])if(!R.external.includes(dep))ok("topological edge "+m+" <- "+dep,I.topological_order.indexOf(dep)<I.topological_order.indexOf(m));
  ok("topological inventory94",I.topological_order.length===94&&new Set(I.topological_order).size===94);
  ok("zero historical selector",eq(R.selected_official_modules,[]));
  ok("Std2 singleton",eq(R.selected_std2_modules,[std]));
  ok("raw gate in stage needs",R.stage_needs.bounded_std2_gzip_and_raw_verification_required_before_installation===true);
  ok("36 synthetic cases",R.stage_needs.required_synthetic_cases===36);
  const api=input.std2["STD2_CONSUMER_API.json"].value;
  ok("complete Std2 api prior",eq(R.prior_std2_verification,api.prior_std2_verification));
  ok("complete appended Std2 row",eq(originalBy[std],api.appended_original_object));
  const prior=R.prior_std2_verification,raw=originalBy[std];
  ok("raw pending",prior.raw_decode_completed===false&&prior.raw_decode_required_before_reuse===true&&raw.bounded_gzip_and_raw_verification_required===true&&raw.raw_object_installed===false&&raw.raw_bounded_decode==="PENDING_BEFORE_INSTALLATION_OR_REUSE");
  ok("Std2 no rebuild or replay",raw.new_compile_requested===false&&raw.proof_replay_requested===false);
  const result=input.std2["STD2_RESULT.json"].value,auth=input.std2["STD2_AUTHENTICATION.json"].value,retention=input.std2["STD2_RETENTION.json"].value,review=input.std2["STD2_ROOT_REVIEW.json"].value,pub=input.std2["STD2_PUBLICATION.json"].value;
  ok("both original successful processes retained",result.subjects.length===2&&prior.original_successes.length===2&&result.native_invocations===2&&result.completed_process_records===2);
  for(let n=0;n<2;n++){
    const expected=prior.original_successes[n],r=result.subjects[n],a=auth.objects[n],rr=retention.objects[n];
    ok("same successful original identity "+n,r.module===expected.module&&eq(r.source,expected.source)&&eq(r.object,expected.original_object));
    ok("same complete original execution "+n,eq(r.execution,expected.execution));
    ok("same full original axioms "+n,eq(r.axioms,expected.axioms));
    for(const k of ["module","source","status","original_object","original_envelope","compressed_gzip","execution","axioms","raw_bounded_decode","raw_object_installed"])ok("same two custody records "+n+" "+k,eq(a[k],expected[k])&&eq(rr[k],expected[k]));
    for(const[k,rk]of[["committed_gzip","compressed_gzip"],["committed_envelope","original_envelope"]]){
      ok("exact original locator "+n+" "+k,expected[k].ref===prior.custody.commit&&expected[k].path===prior.custody.prefix+"/"+rr.paths[rk]&&eq(pin(expected[k]),expected[rk]));
    }
  }
  ok("chosen exact cost/axioms/source/object",eq(raw.original_execution,prior.original_successes[1].execution)&&eq(raw.printed_axioms,prior.original_successes[1].axioms)&&eq(raw.source,prior.original_successes[1].source)&&eq(raw.object,prior.original_successes[1].original_object));
  ok("chosen exact gzip",raw.transport.kind==="gzip"&&eq(raw.transport.pin,prior.original_successes[1].compressed_gzip)&&raw.transport.retained_commit===prior.custody.commit&&raw.transport.retained_path===prior.original_successes[1].committed_gzip.path);
  ok("four empty axiom lists",raw.printed_axioms.length===4&&raw.printed_axioms.every(x=>x.axioms.length===0));
  ok("unused two-row omitted",!originalBy[prior.original_successes[0].module]&&!subjectSet.has(prior.original_successes[0].module));
  for(const[k,n]of[["result","STD2_RESULT.json"],["authentication","STD2_AUTHENTICATION.json"]])ok("prior metadata pin "+k,eq(prior[k],input.std2[n].pin));
  for(const[k,n]of[["retention","STD2_RETENTION.json"],["root_review","STD2_ROOT_REVIEW.json"],["publication","STD2_PUBLICATION.json"]])ok("custody metadata pin "+k,eq(prior.custody[k],input.std2[n].pin));
  ok("custody actual reference",pub.final_reference_readback.object.sha===prior.custody.commit&&pub.final_reference_readback.ref==="refs/heads/"+prior.custody.reference);
  ok("custody boundary",pub.commit===prior.custody.commit&&pub.tree===prior.custody.tree&&pub.sole_parent===prior.head_sha&&pub.owned_files===36&&pub.added===36&&pub.modified===0&&pub.deleted===0&&pub.outside_changes===0);
  ok("root review exact boundary",review.candidate.commit===pub.commit&&review.candidate.tree===pub.tree&&review.passed===96&&review.failed===0);
  ok("no historical raw adoption",pub.raw_gzip_decodes===0&&pub.raw_installs===0&&review.raw_gzip_decodes===0&&review.raw_installs===0);
  const flat=[],seen=new Set();
  for(const row of R.source_packet.closed_source_reviews)for(const key of["review","comparison"]){const p=row[key];if(!seen.has(p.git_blob)){seen.add(p.git_blob);flat.push(p);}}
  ok("12 exact flat report/comparison pins",R.source_reviews.length===12&&eq(flat,R.source_reviews));
  for(const p of R.source_reviews)ok("flat pin consumable "+p.git_blob,eq(Object.keys(p).sort(),["bytes","git_blob","sha256"])&&eq(p,input.blobs[p.git_blob].pin));
  ok("complete source mapping preserved",eq(O.source_packet.closed_source_reviews,R.source_packet.closed_source_reviews)&&eq(R.source_packet.closed_source_reviews,I.source_reviews));
  ok("actual consumer uses flat pins",input.controller.text.includes('for review in manifest["source_reviews"]:')&&input.controller.text.includes("data = git_blob(review, token)"));
  return {schema:"p196-native7-independent-restoration-comparison-v1",status:"PASS_METADATA_ONLY_NO_EXECUTION",
    inputs:{current:input.current.pin,baseline:input.baseline.pin,old:input.old.pin,basis:input.basis.pin,index:input.index.pin,inverse:input.inverse.pin,correction:input.correction.pin,controller:input.controller.pin},
    checks,passed:checks.length,failed:0,scope:R.scope,full_record_comparisons:I.original_records,
    committed_source_readbacks:input.committed_reads,
    qualification:"All original row metadata and qualifications are compared in full. No object payload, decoder, compiler, fixture, original log or archive was accessed or invoked. Closed mathematical source peers are reused, not repeated."};
}
