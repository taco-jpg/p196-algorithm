function verify238MarkerSource(files,H){
 const observations=[];function ck(name,ok,detail){observations.push({name,pass:!!ok,...(detail===undefined?{}:{detail})});}
 const source=files["original/OneEightLow111TwelveMiddleSuccessor.lean.txt"],marked=files["source/OneEightLow111TwelveMiddleSuccessor.lean.txt"],audit=files["source/OneEightLow111TwelveMiddleSuccessorAudit.lean.txt"],recipe=JSON.parse(files["MARKER_INSERTION_RECIPE.json"]),records=JSON.parse(files["DIAGNOSTIC_MARKER_RECORDS.json"]);
 ck("original exact reviewed bytes",H.fingerprint(source).git_blob_sha1==="e6be8d7f5f88fa546dcbdecdf31cfe88a51a8a4d");
 ck("audit exact full reference bytes",H.fingerprint(audit).git_blob_sha1==="f4330bd39de8c0438734f7f7e5ebaada1c809dab");
 let stripped=marked;
 for(const e of [...recipe.edits].reverse()){ck("unique exact marker "+e.sequence,stripped.split(e.text).length===2);stripped=stripped.replace(e.text,"");}
 ck("whole source exact stripping inverse",stripped===source);
 ck("marked pin",JSON.stringify(H.fingerprint(marked))===JSON.stringify(recipe.marked));
 ck("marker counts",records.length===41&&recipe.edits.length===41&&recipe.marker_count===41);
 ck("all 19 declarations marked",recipe.declarations.length===19);
 const phases=records.map(x=>JSON.parse(x));ck("ordered sequence",phases.every((x,i)=>x.sequence===i));
 for(const d of recipe.declarations){ck("before and after "+d.name,phases.filter(x=>x.declaration===d.name&&x.phase==="BEFORE_DECLARATION").length===1&&phases.filter(x=>x.declaration===d.name&&x.phase==="AFTER_DECLARATION").length===1);ck("whole original declaration "+d.name,JSON.stringify(H.fingerprint(source.slice(d.start,d.end)))===JSON.stringify(d.whole_original_block));}
 ck("sole import unchanged",JSON.stringify(marked.match(/^import .+$/gm))===JSON.stringify(source.match(/^import .+$/gm)));
 ck("original commands unchanged",JSON.stringify(marked.match(/^#(?:check|print axioms) .+$/gm))===JSON.stringify(source.match(/^#(?:check|print axioms) .+$/gm)));
 ck("four source and four audit outputs",(source.match(/^#(?:check|print axioms) /gm)||[]).length===4&&(audit.match(/^#(?:check|print axioms) /gm)||[]).length===4);
 ck("41 flushes and 41 marker evals",(marked.match(/^  handle.flush$/gm)||[]).length===41&&(marked.match(/^#eval IO.FS.withFile /gm)||[]).length===41);
 ck("capture size bounded",H.fingerprint(records.join("\n")+"\n").bytes===3369&&3369<=8192);
 ck("marker commands limited to append putStrLn flush",recipe.edits.every(e=>e.text.includes('IO.FS.Mode.append fun handle => do\n  handle.putStrLn ')&&e.text.includes("\n  handle.flush\n")));
 ck("no optional isolation",!marked.includes("P196_SMALL_FOUR_231")&&recipe.proof_or_statement_bytes_changed===0);
 return {schema:"p196-238-marker-current-data-v1",comparisons:observations.length,failed:observations.filter(x=>!x.pass),observations,mathematical_source_suite_reruns:0,native_execution:0};
}
