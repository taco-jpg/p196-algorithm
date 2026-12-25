function(files,H,U) {
    const checks=[];
    function ok(value,label){if(!value)throw Error(label);checks.push(label);}
    function f(raw,name){const start=raw.indexOf("def "+name+"(");if(start<0)throw Error(name);let end=raw.indexOf("\ndef ",start+4),cl=raw.indexOf("\nclass ",start+4);if(cl>=0&&(end<0||cl<end))end=cl;return raw.slice(start,end<0?undefined:end).trimEnd()+"\n";}
    function inverse(current,record,label){ok(H(current)===record.sha256,label+" current hash");let text=current;for(const e of [...record.edits].reverse()){for(const p of [...e.result_positions].reverse()){ok(text.slice(p,p+e.new.length)===e.new,label+" replacement span");text=text.slice(0,p)+e.old+text.slice(p+e.new.length);}ok(H(text)===e.before_sha256,label+" inverse digest");ok(U(text).length===e.before_bytes,label+" inverse byte count");}ok(H(text)===record.parent_sha256,label+" parent hash");return text;}
    const s=files["export_original_diagnostic.py"],p=JSON.parse(files["plan.json"]),w=files["workflow.yml.draft"],d=JSON.parse(files["source_derivation.json"]);
    ok(U(s).length===19454 && H(s)==="41753c0b76715b69c64814d4c00ae60213c411f467fbacb89d272b982f151155","exact exporter");
    ok(p.script_sha256===H(s)&&p.workflow_sha256===H(w),"plan source/workflow");
    let back=inverse(s,d.final_custody_delta,"custody");
    back=inverse(back,d.transport,"chunk transport");
    back=inverse(back,d.scope,"diagnostic scope");
    ok(back===files["history/parent_export_saved_diagnostic.py.txt"],"complete original carrier inverse");
    ok(inverse(w,JSON.parse(files["workflow_derivation.json"]),"workflow")===files["history/parent_workflow.yml.txt"],"complete original workflow inverse");
    for(const name of ["need","sha","strict_json","fields","safe_name","immutable","emit","download_carrier"])
        ok(f(s,name)===f(back,name),"unchanged helper "+name);
    ok(s.includes("method='GET'")&&(s.match(/method='GET'/g)||[]).length===3,"three GET-only request constructors");
    for(const bad of ["method='POST'","method='PATCH'","method='PUT'","subprocess","os.system","eval(","exec(","compile(","ast.parse"])
        ok(!s.includes(bad),"no execution/mutation token "+bad);
    ok(!s.includes("\u0000"),"no embedded NUL");
    for(const token of ["len(infos) <= 512","len(files) == FILES","<= 64 * 1024**2","<= 4 * 1024**2","len(chosen) <= 64","sum(x.file_size for x in chosen) <= MAX_SELECTED","'bytes': len(chunk), 'sha256': sha(chunk)","'original_compiler_status': None","'original_stage_status': 'NOT_INTERPRETED'","'original_proof_acceptance': False","'git_write_calls': 0","need(not out.exists() and not out.is_symlink()","[p['sha'] for p in current['parents']] == [review['reviewed_commit']]"])
        ok(s.includes(token),"retained boundary "+token);
    ok(p.carrier_run===51773701420&&p.carrier_job===160056905254&&p.carrier_artifact===17844435224&&p.carrier_bytes===2221269&&p.carrier_files===377,"actual original identity");
    const run=JSON.parse(files["reference/provider/run.json"]),jobs=JSON.parse(files["reference/provider/jobs.json"]),art=JSON.parse(files["reference/provider/artifacts.json"]).artifacts;
    ok(run.id===p.carrier_run&&run.run_attempt===1&&run.head_sha===p.carrier_source&&run.conclusion==="failure","original terminal run");
    ok(jobs.total_count===1&&jobs.jobs[0].id===p.carrier_job&&jobs.jobs[0].conclusion==="failure","original terminal job");
    ok(art.length===1&&art[0].id===p.carrier_artifact&&art[0].size_in_bytes===p.carrier_bytes&&art[0].digest==="sha256:"+p.carrier_sha256,"original sole artifact");
    ok(files["reference/provider/job.log"].includes("there will be 377 files uploaded"),"observed member count");
    ok(H(files["reference/original_source.lean.txt"])===p.depth_source_sha256&&U(files["reference/original_source.lean.txt"]).length===16330,"frozen original depth source");
    ok(H(files["reference/original_hosted_plan.json"])==="cca96f318bcad14fb5b3a10a051b7df7418104d4dff4fdf307ba2c6f0a03f35a","original compile plan");
    ok(H(files["reference/original_hosted_coordinator.py.txt"])==="7718eeea980f57215140831dd74f459ee7b0587d7de8bb8b875615c786308697","original coordinator");
    ok(H(files["reference/original_compile_harness.py.txt"])==="18643324e6e25594981914661cc54a7c8632537d3255032ef68643e67ecb6265","original harness");
    ok(w.includes("contents: read")&&w.includes("actions: read")&&!w.includes("contents: write")&&w.includes("if: always()"),"read-only permissions and retention");
    ok(!("dispatch.json" in files)&&!("independent_review.json" in files),"no executable activation/review binding");
    return {status:"PASS_METADATA_STRING_AND_HASH_VALIDATION_ONLY",checks:checks.length,labels:checks,script_sha256:H(s),plan_sha256:H(files["plan.json"]),workflow_sha256:H(w),python_ast_calls:0,script_calls:0,compiler_calls:0,checker_calls:0,artifact_downloads:0,archive_scans:0};
}
