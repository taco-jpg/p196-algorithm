(function verify(input,textPin){
 const checks=[];function check(name,pass,detail){checks.push({name,pass:!!pass,...(detail||{})});if(!pass)throw Error(name);}
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 for(const [name,v] of Object.entries(input.blobs)){const p=textPin(v.text);check("complete input identity "+name,p.git_blob===v.pin.git_blob&&p.sha256===v.pin.sha256&&p.bytes===v.pin.bytes);}
 const tx=n=>input.blobs[n].text,js=n=>JSON.parse(tx(n)),inv=js("inverse"),api=js("API"),bindings=js("bindings"),contract=js("contract"),outer=js("producer_outer"),plan=js("result_plan");
 for(const kind of ["publisher","workflow"]){const d=inv[kind];check(kind+" baseline exact",d.baseline_full===tx("baseline_"+kind));check(kind+" current exact",d.current_full===tx("current_"+kind));let f=d.baseline_full;for(const g of d.groups){check(kind+" substitution count "+g.name,f.split(g.from).length-1===g.count&&g.count>0);check(kind+" replacement unambiguous "+g.name,!f.includes(g.to));f=f.split(g.from).join(g.to);}check(kind+" full forward inverse",f===d.current_full);for(const g of [...d.groups].reverse())f=f.split(g.to).join(g.from);check(kind+" full reverse inverse",f===d.baseline_full);}
 const p=tx("current_publisher"),w=tx("current_workflow");
 check("publisher changes limited to fixed substitutions",inv.algorithm_changes===0&&inv.resource_changes===0);
 check("publisher source pin",api.publisher.git_blob===input.blobs.current_publisher.pin.git_blob);
 function declarations(t){const ls=t.split("\n"),out=[];for(let i=0;i<ls.length;i++){const m=/^( *)(def|class) ([A-Za-z_]\w*)/.exec(ls[i]);if(!m)continue;const indent=m[1].length;let j=i+1;while(j<ls.length){const l=ls[j];if(l.trim()&&!l.trimStart().startsWith("#")&&l.length-l.trimStart().length<=indent)break;j++;}out.push({name:m[3],kind:m[2],indent,full:ls.slice(i,j).join("\n")+(j<ls.length?"\n":"")});}return out;}
 const cd=declarations(p),bd=declarations(tx("baseline_publisher"));check("complete declaration coverage",cd.length===15&&bd.length===15&&api.declarations.length===15);
 for(let i=0;i<cd.length;i++){const a=api.declarations[i],c=cd[i],b=bd[i];check("declaration identity "+c.name,a.name===c.name&&b.name===c.name&&a.indent===c.indent&&a.kind===c.kind);check("complete current declaration "+c.name,a.current_full===c.full&&same(textPin(c.full),a.current_pin));check("complete baseline declaration "+c.name,a.baseline_full===b.full&&same(textPin(b.full),a.baseline_pin));check("literal identity classification "+c.name,a.byte_identical===(c.full===b.full));}
 check("all nested archival algorithms unchanged",api.declarations.filter(x=>x.indent>0).every(x=>x.byte_identical));
 check("only three outer declarations differ",same(api.declarations.filter(x=>!x.byte_identical).map(x=>x.name),["request","inspect_packed_member","main"]));
 check("actual baseline executed success",bindings.baseline.fresh_run.id===52203652701&&bindings.baseline.fresh_run.head_sha==="296d0041070beb624a0d43ccf0ac74899b94be19"&&bindings.baseline.fresh_run.conclusion==="success"&&bindings.baseline.fresh_run.run_attempt===1);
 check("actual producer executed success",bindings.producer.fresh_run.id===52199351870&&bindings.producer.fresh_run.head_sha==="b00ffcc821875b00a5648088d06b40866bfb5f67"&&bindings.producer.fresh_run.conclusion==="success"&&bindings.producer.fresh_run.run_attempt===1);
 check("consumed ownlog preserved",bindings.producer.ownlog_status==="CONSUMED_FOREVER"&&contract.producer.ownlog==="CONSUMED_FOREVER_DO_NOT_REQUEST");
 for(const e of contract.originals){const a=bindings.producer.fresh_artifacts.artifacts.find(a=>a.id===e.id);check("exact new artifact metadata "+e.id,!!a&&a.name===e.name&&a.size_in_bytes===e.bytes&&a.digest==="sha256:"+e.sha256&&!a.expired&&e.state==="UNREQUESTED_ROOT_EXCLUSIVE");check("exact artifact literal "+e.id,p.includes(e.id+": ("+e.bytes+', "'+e.sha256+'", "'+e.role+'")'));}
 check("receipt first once",p.includes("for aid in (18012554667, 18014335175):")&&same(contract.acquisition_order,[18012554667,18014335175]));
 check("producer workflow exact receipt field",tx("producer_workflow").includes("original_left_native_retried=False")&&p.includes('assert upload["original_left_native_retried"] is False'));
 check("same result plan complete digest",input.blobs.result_plan.pin.sha256===outer.result_intake.plan.sha256&&p.includes('INTAKE_PLAN_SHA = "'+input.blobs.result_plan.pin.sha256+'"'));
 check("exact expected accepted LEFT target",same(plan.transport_artifact.accepted_target_order,["P196.NeutralNineCap.EightBulkPhaseTwoSixLeftBoundaryPorts"])&&plan.transport_artifact.accepted_pair_count===624&&plan.transport_artifact.baseline_pair_count===623);
 check("old failed batch preserved",plan.transport_artifact.master_status==="failed"&&outer.expected_result.accepted_endpoint_count===5&&same(outer.expected_result.excluded_target_order,["P196.NeutralNineCap.EightBulkPhaseSevenLeftCropSeam","P196.NeutralNineCap.EightBulkPhaseSevenSeamHeadRestrictions"]));
 const required=[
  'assert path in ("/git/blobs", "/git/trees")','assert method == "GET" and body is None','assert os.environ["GITHUB_RUN_ATTEMPT"] == "1"','assert prior["total_count"] == len(prior["workflow_runs"]) == 1',
  'resource.setrlimit(resource.RLIMIT_AS, (1024**3, 1024**3))','resource.setrlimit(resource.RLIMIT_CPU, (600, 600))','signal.setitimer(signal.ITIMER_REAL, 1200)',
  'PART = 4 * 1024**2','MAX_EXPANDED = 512 * 1024**2','MAX_MEMBER = 64 * 1024**2','assert 0 < len(infos) <= 10000',
  'assert sum(i.file_size for i in infos) <= MAX_EXPANDED','assert info.file_size <= MAX_MEMBER','assert MAX_MEMBER < info.file_size <= MAX_EXPANDED',
  '"original_member_git_blob_created": False','all_original_archive_bytes_preserved=True','selected_member_publication_complete=True',
  '"all_original_members_individually_published": False','"distinct_Left_on_Crop623_successor624_semantic_admission_performed": False',
  'assert upload["proof_actions"] == upload["runtime_downloads"] == 0','STATE["artifacts"][-1]["status"] = "OPAQUE_ORIGINAL_ARCHIVE_PRESERVED"'
 ];
 for(const s of required)check("preserved code contract "+s,p.includes(s));
 check("publisher runtime hash gate",w.includes("p.stat().st_size == "+input.blobs.current_publisher.pin.bytes)&&w.includes(input.blobs.current_publisher.pin.sha256));
 check("Python AST before execution",w.indexOf("ast.parse(")<w.indexOf("timeout --signal=TERM"));
 check("workflow pinned actions",w.includes("actions/checkout@11d5960a326750d5838078e36cf38b85af677262")&&w.includes("actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02"));
 check("workflow first branch and permissions",w.includes("branches: [research/e8-left-after-crop623-intake01-first-result-collector01]")&&w.includes("cancel-in-progress: false")&&w.includes("contents: write")&&w.includes("actions: read"));
 check("fixed workflow resource caps",w.includes("timeout-minutes: 30")&&w.includes("timeout --signal=TERM --kill-after=30s 1260s"));
 check("workflow asserts no semantic acceptance",w.includes("r['distinct_Left_on_Crop623_successor624_semantic_admission_performed'] is False"));
 check("no new actual map inferred",Object.values(contract.actual_successor).every(x=>x===null));
 return {schema:"p196.e8.left-first-large-collector.static-checks.v1",status:"PASS",checks,check_count:checks.length,failures:checks.filter(x=>!x.pass),original_requests:0,opaque_reads:0,proof_calls:0,semantic_admission:false};
})
