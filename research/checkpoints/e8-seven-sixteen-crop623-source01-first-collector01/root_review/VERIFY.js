function verifyFixedCollectorRoot(input,H,G){
 const checks=[],eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
 const ck=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail?{detail}:{})});
 const C=input.config,B=input.baselinePublisher,W=input.baselineWorkflow,P=input.publisher,Y=input.workflow;
 for(const r of input.payloads)ck("complete previously read ordinary bytes "+r.pin.git_blob,eq(G.textPin(r.text),r.pin),{path:r.path,pin:r.pin});
 const oldSlug="e8-phase-nine-fifth-carry624-source01-first-collector01";
 const oldProducer="e8-phase-nine-fifth-carry624-source-prepare01";
 const oldCI="e8_phase_nine_fifth_carry624_source01_first_collector01_v1";
 const oldDict='EXPECTED = {\n    18007437282: (483, "9bdc5d5abfa41337584d38ed0203e52900bb530001be8dc43d69ea82708a5e19", "original_upload_receipt"),\n    18006169950: (7981072, "7a679bba3e5a34d845daa5555247929392f17e0bd900efad97853a51c97756eb", "original_output"),\n}';
 const dict="EXPECTED = {\n"+C.artifacts.map(a=>"    "+a.id+": ("+a.bytes+", "+JSON.stringify(a.sha256)+", "+JSON.stringify(a.label)+"),").join("\n")+"\n}";
 const loop="for aid in ("+C.artifacts.map(a=>a.id).join(", ")+(C.artifacts.length===1?",":"")+"):";
 const replacements=[
 ['"""Preserve exact successful Phase-nine Fifth Carry624 SOURCE01 preparation artifacts as immutable Git objects only."""',C.description,1],
 [oldSlug,C.slug,3],["ORIGINAL_RUN = 52188121482","ORIGINAL_RUN = "+C.run,1],
 ["ORIGINAL_JOB = 161381209438","ORIGINAL_JOB = "+C.job,1],
 ['ORIGINAL_HEAD = "5678c3f2328262623695687b3ee293b80f12a274"','ORIGINAL_HEAD = '+JSON.stringify(C.head),1],
 [oldDict,dict,1],['PREFIX = "reports/research/EightPhaseNineFifthCarry624Source01/52188121482"',"PREFIX = "+JSON.stringify(C.prefix),1],
 [oldProducer,C.producerSlug,2],["for aid in (18007437282, 18006169950):",loop,1]
 ];
 function replaceAll(s,arr,which){for(const [old,next,count]of arr){ck(which+" exact literal count "+old.slice(0,60),s.split(old).length-1===count);s=s.split(old).join(next);}return s;}
 ck("independently regenerated complete publisher",replaceAll(B,replacements,"publisher")===P);
 const wp=[["E8 immutable original successful Phase-nine Fifth Carry624 SOURCE01 publication",C.title,1],[oldSlug,C.slug,7],[oldCI,C.ci,4],["assert p.stat().st_size == 15240","assert p.stat().st_size == "+G.textPin(P).bytes,1],["2844011fc9bac33840a8225d041220cd0b9a08ab0becb2f0ed6ee6ac907da1e0",G.textPin(P).sha256,1]];
 ck("independently regenerated complete workflow",replaceAll(W,wp,"workflow")===Y);
 ck("fixed current full publisher pin",eq(G.textPin(P),C.publisherPin));
 ck("fixed current full workflow pin",eq(G.textPin(Y),C.workflowPin));
 const r=input.freshProducerRun,b=input.freshBaselineRun;
 ck("fresh successful executed baseline",b.id===52196506192&&b.head_sha==="c42f5f98baddb0283b03ef2ba86f41df361ab92d"&&b.run_attempt===1&&b.status==="completed"&&b.conclusion==="success");
 ck("fresh producer exact successful attempt",r.id===C.run&&r.head_sha===C.head&&r.head_branch==="research/"+C.producerSlug&&r.path===".github/workflows/research-"+C.producerSlug+".yml"&&r.run_attempt===1&&r.status==="completed"&&r.conclusion==="success");
 const terminal=input.producerTerminal;
 const artifacts=terminal.own_artifacts.artifacts;
 for(const a of C.artifacts){const m=artifacts.find(x=>x.id===a.id);ck("selected original exact saved metadata "+a.id,!!m&&m.size_in_bytes===a.bytes&&m.digest==="sha256:"+a.sha256&&!m.expired&&m.workflow_run.id===C.run&&m.workflow_run.head_sha===C.head);ck("fixed raw selection literal "+a.id,P.includes(a.id+": ("+a.bytes+", "+JSON.stringify(a.sha256)+", "+JSON.stringify(a.label)+"),"));}
 for(const id of C.excludedArtifacts||[])ck("excluded previously consumed or unnecessary original "+id,!P.includes(String(id)));
 ck("only selected explicit acquisition tuple",P.includes(loop)&&!P.includes("sorted(EXPECTED)"));
 ck("all bytes of archive handler unchanged",P.slice(P.indexOf("            data = download(aid)"),P.indexOf("        flush()\n        STATE.update"))===B.slice(B.indexOf("            data = download(aid)"),B.indexOf("        flush()\n        STATE.update")));
 ck("raw original flushed before interpreting ZIP",P.indexOf('STATE["artifacts"][-1]["status"] = "OPAQUE_ORIGINAL_ARCHIVE_PRESERVED"')<P.indexOf("with zipfile.ZipFile(io.BytesIO(data)) as z:"));
 ck("all ordinary members retained",P.includes("raw = z.read(info)")&&P.includes('add(PREFIX + "/" + EXPECTED[aid][2] + "/" + rel.as_posix(), raw,'));
 ck("no job-log acquisition",!P.includes('"/logs"')&&!P.includes("logs_url"));
 ck("no compiler or nested runtime invocation",!/\bsubprocess\b|os\.system|lake build|lean --/.test(P));
 ck("producer log custody preserved",C.logState==="CONSUMED_FOREVER"||C.logState==="POSSIBLY_CONSUMED_RESPONSE_LOST_NEVER_RETRY");
 ck("successful author static reproduction",input.authorReproductionPass);
 ck("complete fresh candidate tree",input.freshCandidate.status==="PASS"&&input.freshCandidate.failures.length===0&&input.freshCandidate.candidate===C.candidate);
 ck("complete fresh detached author closure",input.freshAuthor.status==="PASS"&&input.freshAuthor.failures.length===0&&input.freshAuthor.parent===C.candidate);
 ck("no new mathematical claim",C.newAcceptedEndpoints===0);
 return{schema:"p196.e8.root-fixed-collector-independent-checks.v1",status:checks.every(c=>c.pass)?"PASS":"BLOCKED",check_count:checks.length,checks,source_review_repeated:false,compiler_calls:0,original_calls:0,log_calls:0,ref_actions:0};
}