(function verifyIndependentSixth(input,G){
 const t=input.texts,f=input.fresh,checks=[];const ok=(name,pass,detail)=>{checks.push({name,pass:!!pass,detail});if(!pass)throw Error(name);};
 const s=t.publisher,w=t.workflow,b=t.baseline_publisher,bw=t.baseline_workflow;
 const pairs=[
 ["failed Core624 intake diagnostic metadata","failed Sixth-on-Carry624 intake diagnostic metadata"],
 ["e8-core624-intake-first-diagnostic-collector01","e8-sixth-carry624-intake-first-diagnostic-collector01"],
 ["ORIGINAL_RUN = 52101028488","ORIGINAL_RUN = 52207878697"],
 ["ORIGINAL_JOB = 161101735997","ORIGINAL_JOB = 161444531940"],
 ["2e8a76c1fbe8f78ab026641f4395c1ef9f189969","8d3d6cac0fb8cb7d9357ce668637b74ed5fd814e"],
 ["EXPECTED = {\n    17974826623: (136492, \"37a3ab89f2c6bf51ea3aefed795cf9810c74f354677317fe3329099b024788ee\", \"original_metadata\"),\n    17974961121: (450, \"2a92b21ed2e565263c2cb3e1eebb8bcbd13fb274ba54158caf2d690a786cec4f\", \"original_upload_receipt\"),\n}","EXPECTED = {\n    18017381244: (450, \"23d19e52f2f317d07eeb06540e4e9c43a997bbde49c9cad5056e20b4b3179c4a\", \"original_upload_receipt\"),\n    18016951464: (163424, \"600d41ef0290b8ecac66ff5a68e0c367309f1fb06bfb6f363a3e0a0484dba182\", \"original_metadata\"),\n}"],
 ["reports/research/EightCore624IntakeFailureMetadata01/52101028488","reports/research/EightSixthCarry624IntakeFailureMetadata01/52207878697"],
 ["e8-core02-after-crop623-intake01","e8-sixth-after-carry624-intake01"],
 ["for aid in sorted(EXPECTED):","for aid in (18017381244, 18016951464):"]];
 const apply=(x,ps)=>ps.reduce((z,[a,b])=>z.split(a).join(b),x);
 ok("independently derived complete publisher",apply(b,pairs)===s);
 ok("complete publisher reverse restores baseline",apply(s,[...pairs].reverse().map(([a,b])=>[b,a]))===b);
 const wp=[["Core624 intake diagnostic metadata","Sixth-on-Carry624 intake diagnostic metadata"],pairs[1],["e8_core624_intake_first_diagnostic_collector01_v1","e8_sixth_carry624_intake_first_diagnostic_collector01_v1"],["p.stat().st_size == 15152","p.stat().st_size == 15199"],["2978c9dfa9cc37c9ba3b986ebe60c00e8bf4cc7222d4e359f3cd4e904845f654","65f401f2f189cdec23214c78bd67b4ffe90187321b2de134e5674e5ea12c7241"]];
 ok("independently derived complete workflow",apply(bw,wp)===w);
 ok("complete workflow reverse restores baseline",apply(w,[...wp].reverse().map(([a,b])=>[b,a]))===bw);
 ok("fresh successful baseline binding",f.baseline_run.id===52111459423&&f.baseline_run.head_sha==="da93fbded026611214ebaf8a26670f11c0da0ccb"&&f.baseline_run.conclusion==="success"&&f.baseline_run.run_attempt===1);
 ok("fresh unique baseline job",f.baseline_jobs.jobs.length===1&&f.baseline_jobs.jobs[0].id===161135214669&&f.baseline_jobs.jobs[0].conclusion==="success");
 ok("fresh failed producer binding",f.producer_run.id===52207878697&&f.producer_run.head_sha==="8d3d6cac0fb8cb7d9357ce668637b74ed5fd814e"&&f.producer_run.conclusion==="failure"&&f.producer_run.run_attempt===1);
 ok("fresh unique failed producer job",f.producer_jobs.jobs.length===1&&f.producer_jobs.jobs[0].id===161444531940&&f.producer_jobs.jobs[0].conclusion==="failure");
 for(const k of ["fresh_candidate","fresh_author","baseline_deploy","producer_deploy"])ok("complete canonical fresh "+k,f[k].status==="PASS"&&f[k].failures.length===0&&f[k].overwrites===0&&f[k].deletions===0,{checks:f[k].check_count});
 ok("deployed baseline controls are existing identical leaves",f.baseline_deploy.reused.length===2&&f.baseline_deploy.additions.length===0);
 ok("deployed producer controls are existing identical leaves",f.producer_deploy.reused.length===3&&f.producer_deploy.additions.length===0);
 ok("only new candidate additions",f.fresh_candidate.additions.length===30);
 ok("two selected original downloads only",s.match(/for aid in \(([^)]+)\):/)[1]==="18017381244, 18016951464"&&!s.includes("18016512935"));
 ok("raw ZIP flushed before any ZIP inspection",s.indexOf('OPAQUE_ORIGINAL_ARCHIVE_PRESERVED')<s.indexOf('with zipfile.ZipFile'));
 ok("every safe ordinary archive member retained",s.includes('raw = z.read(info)')&&s.includes('add(PREFIX + "/" + EXPECTED[aid][2] + "/" + rel.as_posix(), raw,'));
 ok("no intake success or packed result predicate",!s.includes("actual625")&&!s.includes("original_sixth_native_retried")&&!s.includes("ORIGINAL_PREFIX_INTAKE_AND_TRANSPORT_PASS"));
 ok("producer log cannot be fetched by collector",!s.includes("/logs")&&!w.includes("/logs"));
 ok("source hash and byte size are exact workflow gates",G.textPin(s).bytes===15199&&G.textPin(s).sha256==="65f401f2f189cdec23214c78bd67b4ffe90187321b2de134e5674e5ea12c7241"&&w.includes(G.textPin(s).sha256));
 ok("unchanged finite resource ceilings",s.includes('(1024**3, 1024**3)')&&s.includes('(600, 600)')&&s.includes('ITIMER_REAL, 1200')&&w.includes('1260s python3'));
 ok("unchanged bounded regular ZIP member processing",s.includes('MAX_MEMBER = 64 * 1024**2')&&s.includes('MAX_EXPANDED = 512 * 1024**2')&&s.includes('kind in (0, stat.S_IFREG, stat.S_IFDIR)'));
 ok("only immutable object writes",s.includes('assert path in ("/git/blobs", "/git/trees")'));
 ok("first attempt and unique run gates",s.includes('prior["total_count"] == len(prior["workflow_runs"]) == 1')&&s.includes('os.environ["GITHUB_RUN_ATTEMPT"] == "1"'));
 ok("producer preserved actual receipt field",t.producer_workflow.includes("original_sixth_native_retried=False"));
 ok("actual child diagnostic path derives from phase and label",t.producer_wrapper.includes('prefix = c["evidence"] / (c["phase"] + "-" + label)')&&t.producer_wrapper.includes('prefix.with_suffix(".stderr.log").open("xb")')&&t.producer_wrapper.includes('command(c, "fixed-after622"'));
 ok("producer uploaded all evidence",t.producer_workflow.includes('e8-sixth-after-carry624-intake01/evidence/**'));
 ok("known outer failure matches diagnostic target",t.producer_saved_raw.includes("Metadata command failed: fixed-after622"));
 ok("current ownlog custody qualification",input.ownlog==="CONSUMED_FOREVER"&&input.originals==="UNREQUESTED_ROOT_EXCLUSIVE");
 return {schema:"p196.e8.sixth-diagnostic-root-independent-checks.v1",status:"PASS",check_count:checks.length,checks};
})