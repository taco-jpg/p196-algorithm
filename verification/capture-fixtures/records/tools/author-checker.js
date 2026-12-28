return (function verify(H,I){
 const checks=[],models=[];
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function eq(a,b){if(a===null||b===null||typeof a!=="object"||typeof b!=="object")return a===b;if(Array.isArray(a)||Array.isArray(b))return Array.isArray(a)&&Array.isArray(b)&&a.length===b.length&&a.every((v,k)=>eq(v,b[k]));const ak=Object.keys(a).sort(),bk=Object.keys(b).sort();return same(ak,bk)&&ak.every(k=>eq(a[k],b[k]));}
 const check=(name,pass,details=null)=>checks.push({name,pass:!!pass,details});
 function pinRecord(name,r){check(name+" whole identity",eq(H.pin(r.complete_utf8),r.identity),r.identity);}
 for(const name of ["runner","workflow","predecessor","source_template","authority_template","contract","recipe","correspondence"])pinRecord(name,I[name]);
 for(const [name,r] of Object.entries(I.inputs))pinRecord(name,r);
 const R=I.runner.complete_utf8,W=I.workflow.complete_utf8,P=I.predecessor.complete_utf8,T=I.inputs["fixtures/test_preparation_mode.py"].complete_utf8;
 const C=JSON.parse(I.contract.complete_utf8),Q=JSON.parse(I.recipe.complete_utf8),S=JSON.parse(I.source_template.complete_utf8),A=JSON.parse(I.authority_template.complete_utf8),D=JSON.parse(I.correspondence.complete_utf8);
 function constant(name){const m=R.match(new RegExp("^"+name+" = (.+)$","m"));if(!m)throw Error("constant "+name);return JSON.parse(m[1]);}
 const inputs=constant("INPUTS"),limits=constant("LIMITS"),names=constant("EXPECTED_METHODS");
 for(const [name,r] of Object.entries(I.inputs))check("runtime input "+name,eq(inputs[name],r.identity));
 check("four inputs",Object.keys(inputs).length===4);
 check("input byte sum",Object.values(inputs).reduce((s,p)=>s+p.bytes,0)===159974&&C.inputs_total_bytes===159974);
 check("runner binding",eq(S.binding.runner,I.runner.identity));
 check("workflow binding",eq(constant("WORKFLOW_TEMPLATE"),I.workflow.identity));
 check("all exact subject bindings",eq(C.subject,S.binding)&&eq(A.subject,S.binding)&&eq(Q.subject,S.binding));
 check("recipe exact links",eq(Q.runtime_contract,I.contract.identity)&&eq(Q.source_review_template,I.source_template.identity)&&eq(Q.authority_template,I.authority_template.identity));
 check("inert source template",S.status===null&&S.reviewer_task===null&&S.independent_peer===null);
 check("inert authority",A.enabled===false&&A.issuer_task===null&&A.source_review===null&&A.issued_at===null&&A.expires_at===null&&A.control_branch===null);
 check("current authorization24/26",R.includes("ASSEMBLY_FENCE = 24\nTRANSPORT_FENCE = 26\n")&&A.owner.assembly_fence===24&&A.owner.transport_fence===26);
 check("old test contexts literal",T.includes('"ASSEMBLY_FENCE":23,"TRANSPORT_FENCE":25')&&I.inputs["fixtures/accounting.bootstrap.py"].complete_utf8.includes("ASSEMBLY_FENCE = 23")&&I.inputs["fixtures/prior-accounting.bootstrap.py"].complete_utf8.includes("ASSEMBLY_FENCE = None")&&I.inputs["fixtures/prior-accounting.bootstrap.py"].complete_utf8.includes("TRANSPORT_FENCE = None"));
 check("fixed sole parent",R.includes('CONTROL_PARENT = "4c57e2cf5095ef56772ddf34d953a9a94ad3d2f2"')&&A.expected_parent===C.fixed_parent&&Q.expected_parent===C.fixed_parent);
 const methods=[...T.matchAll(/^    def (test_[A-Za-z0-9_]+)\(/gm)].map(m=>m[1]);
 check("twenty unchanged methods",same(methods,names)&&same(names,I.method_names)&&names.length===20);
 for(const [k,p] of [["bootstrap","fixtures/accounting.bootstrap.py"],["prior","fixtures/prior-accounting.bootstrap.py"],["workflow","fixtures/accounting-workflow.template.yml"]])check("actual input guard "+k,T.includes('"'+k+'":"'+I.inputs[p].identity.sha256+'"'));
 for(const option of ["bootstrap","prior-bootstrap","workflow"])check("required actual CLI "+option,T.includes('p.add_argument("--'+option+'",required=True)')&&R.includes('"--'+option+'"'));
 check("sparse MAX_INPUT+1 preserved",T.includes('stream.truncate(scope["MAX_INPUT"]+1)')&&limits.file_bytes===32*1024*1024+1);
 check("actual AST method gate",R.includes('methods==EXPECTED_METHODS and len(methods)==20'));
 for(const d of I.reuse)check("exact reused declaration "+d.name,P.includes(d.complete_utf8)&&R.includes(d.complete_utf8)&&eq(H.pin(d.complete_utf8),d.identity));
 check("fifteen declarations",I.reuse.length===15);
 check("single process argument delta",I.process_pair.after===I.process_pair.before.replace("start_new_session=True)","start_new_session=True,preexec_fn=fixture_limits)")&&R.includes(I.process_pair.after));
 check("process pair full",D.pairs.length===3&&D.pairs[2].before.complete_utf8===I.process_pair.before&&D.pairs[2].after.complete_utf8===I.process_pair.after);
 let total=0;
 for(const [i,p] of D.pairs.entries()){
  pinRecord("pair"+i+" before",p.before);pinRecord("pair"+i+" after",p.after);
  function apply(t,spans,dir){for(let k=spans.length-1;k>=0;k--){const s=spans[k],at=s.before_offset_utf16;check("pair"+i+" "+dir+" span"+k,t.slice(at,at+s.remove_utf8.length)===s.remove_utf8);t=t.slice(0,at)+s.insert_utf8+t.slice(at+s.remove_utf8.length);}return t;}
  check("pair"+i+" forward",apply(p.before.complete_utf8,p.forward_spans,"forward")===p.after.complete_utf8);
  check("pair"+i+" inverse",apply(p.after.complete_utf8,p.inverse_spans,"inverse")===p.before.complete_utf8);
  total+=p.forward_spans.length;
 }
 check("49 spans each direction",total===49&&D.total_forward_spans===49&&D.total_inverse_spans===49);
 check("exact8leaves",C.leaves.length===8&&Q.exact_leaves===8&&new Set(C.leaves.map(x=>x.path)).size===8&&C.leaves.every(x=>x.mode==="100644"));
 check("five raw directories",same(C.raw_directories,["",".github",".github/workflows","controls","fixtures"]));
 check("independent regular nonexecutables",R.includes('len(rows)==8')&&R.includes('value.st_nlink==1')&&R.includes('not value.st_mode & 0o111')&&R.includes("set(rows)==expected"));
 check("scandir errors raise and directories stable",R.includes("with os.scandir(directory) as entries:")&&R.includes('need(stamp(directory.lstat())==before,"Control directory changed")'));
 check("whole poststate",R.includes('need(after==before,"Fixture control/input poststate changed")'));
 check("contents read",W.includes("permissions:\n  contents: read\n")&&!W.includes("contents: write"));
 check("pinned actions",W.includes("actions/checkout@11bd71901bbe5b1630ceea73d27597364c9af683")&&W.includes("actions/upload-artifact@ea165f8d65b6e75b540449e92b4886f43607fa02"));
 check("exact checkout",W.includes("ref: ${{ github.sha }}")&&W.includes("persist-credentials: false")&&W.includes("fetch-depth: 1"));
 check("first-created attempt1",W.includes("github.event.created == true")&&W.includes("github.run_attempt == 1")&&R.includes('event.get("before")=="0"*40')&&R.includes('event.get("forced") is False'));
 check("one subprocess invocation",R.split('run_process("exact-twenty-preparation-capture-SOURCE-fixtures"').length===2&&R.split("subprocess.Popen(").length===2);
 check("no production transport functions",!/^def (?:upload|materialize|run_worker|retain|api|git)\(/m.test(R)&&!/^(?:from|import) [^\n]*(?:\burllib\b|\brequests\b|\bhttp\.client\b)/m.test(R));
 check("DEVNULL and no shell",R.includes("subprocess.DEVNULL")&&R.includes("shell=False,start_new_session=True,preexec_fn=fixture_limits"));
 check("stripped environment",R.includes('env=safe_environment(); env["TMPDIR"]=str(case/"temporary")')&&R.includes('("PATH","HOME","LANG","LC_ALL","TMPDIR","TZ")'));
 check("compatible CPU hard limits",limits.parent_cpu_seconds>=limits.child_cpu_hard_seconds&&limits.child_cpu_soft_seconds<limits.child_cpu_hard_seconds);
 check("wall/cleanup bounds",limits.child_wall_seconds===180&&limits.term_grace_seconds===10&&limits.kill_reap_seconds===10&&limits.parent_wall_seconds===240);
 check("setup reserve40",limits.parent_wall_seconds-limits.child_wall_seconds-limits.term_grace_seconds-limits.kill_reap_seconds===40);
 check("resource values",limits.address_space_bytes===1073741824&&limits.stack_bytes===67108864&&limits.open_files===256&&limits.core_bytes===0);
 check("separate stream limits",limits.accepted_stream_bytes===1048576&&limits.hard_complete_stream_bytes===33554433&&limits.file_bytes===33554433);
 check("unclipped disk reads",!R.includes("stdout[:")&&!R.includes("stderr[:")&&R.includes('stdout=read(folder/"stdout",LIMITS["hard_complete_stream_bytes"])')&&R.includes('stderr=read(folder/"stderr",LIMITS["hard_complete_stream_bytes"])'));
 check("hard boundary uncertainty",R.includes('code==-signal.SIGXFSZ')&&R.includes('"output_truncated":None if boundary else False')&&R.includes('"complete_command_streams_claimed":not boundary'));
 check("strict success",R.includes('stdout==b"" and exact_footer and within')&&R.includes('code==0 and outcome["interruption"] is None and outcome["error"] is None'));
 check("evidence path before assignment",R.includes('need(evidence==case/"evidence","Fixed evidence path")\n        LOG=evidence'));
 check("fresh case fixed upload",W.includes('mkdir -m 700 -- "$fixture_case"')&&W.includes("path: ${{ runner.temp }}/p196-capture-fixtures-${{ github.run_id }}-${{ github.run_attempt }}/evidence/"));
 check("always artifact",W.includes("if: ${{ always() }}")&&W.includes("if-no-files-found: error")&&W.includes("retention-days: 7"));
 check("exit and result retained",W.includes('printf \'%s\\n\' "$fixture_code"')&&W.includes('exit "$fixture_code"')&&W.includes('cat "$P196_FIXTURE_CASE/evidence/result.json"'));
 check("authentication before child",R.indexOf('before=authenticate(control)')<R.indexOf('code,folder,outcome=run_process('));
 check("source authority exact joins",R.includes('rows[name]["identity"]["sha256"]==wanted')&&R.includes('authority.get("source_review")==pin(review_raw)')&&R.includes('review.get("binding")==binding'));
 check("four-render inverse gate",Q.exact_render_substitutions===4&&R.includes('for key in ("P196_FIXTURE_BRANCH",*expected_env):')&&R.includes('pin(workflow.encode())==WORKFLOW_TEMPLATE'));
 check("all actuals unbound",Object.values(C.actual).every(v=>v===null)&&Object.values(Q.actual).every(v=>v===null));
 check("only one test permitted",A.scope.worker_invocations===0&&A.scope.native_invocations===0&&A.scope.original_requests===0&&A.scope.ref_mutations===0&&A.scope.canonical_writes===0&&A.scope.test_invocations===1);
 check("support scope static only",I.peer_support.method_count===20&&I.peer_support.python_execution===null&&I.peer_support.actual_worker_git_network_subprocess_native_calls_in_selected_fixture_paths===0);
 const replacements={P196_FIXTURE_BRANCH:"maintenance/preparation-capture-fixtures-"+"a".repeat(32),P196_FIXTURE_RUNNER_SHA256:I.runner.identity.sha256,P196_FIXTURE_SOURCE_SHA256:"b".repeat(64),P196_FIXTURE_AUTHORITY_SHA256:"c".repeat(64)};
 let rendered=W;
 for(const [key,value] of Object.entries(replacements)){const from="      "+key+": 'UNBOUND'",to="      "+key+": '"+value+"'";check("one render token "+key,rendered.split(from).length===2);rendered=rendered.replace(from,to);}
 let inverse=rendered;for(const [key,value] of Object.entries(replacements))inverse=inverse.replace("      "+key+": '"+value+"'","      "+key+": 'UNBOUND'");
 check("synthetic render whole inverse",inverse===W&&eq(H.pin(inverse),I.workflow.identity));
 function model(name,actual,expected){models.push({name,actual,expected,pass:eq(actual,expected),qualification:"JavaScript logical/static model only, not Python/OS execution or resource-fit evidence."});}
 const footer="\nRan 20 tests in 0.125s\n\nOK\n",re=/\nRan 20 tests in [0-9]+(?:\.[0-9]+)?s\n\nOK\n$/;
 for(const [name,text,wanted] of [["exact20",footer,true],["19",footer.replace("20","19"),false],["21",footer.replace("20","21"),false],["failure",footer.replace("OK","FAILED (failures=1)"),false],["skip",footer.replace("OK","OK (skipped=1)"),false],["trailing",footer+"extra\n",false]])model("unittest footer "+name,re.test(text),wanted);
 for(const n of [0,1048576,1048577,33554432,33554433])model("stream boundary "+n,{accept:n<=1048576,hard_boundary:n>=33554433},{accept:n<=1048576,hard_boundary:n===33554433});
 for(const [a,t,wanted] of [[24,26,true],[23,25,false],[24,25,false],[25,26,false]])model("fence "+a+"/"+t,a===24&&t===26,wanted);
 for(const [label,issued,now,expires,wanted] of [["valid",0,1,1800,true],["notyet",2,1,1800,false],["expired",0,1800,1800,false],["too-long",0,1,1801,false],["short-remaining",0,1561,1800,false],["exact-remaining",0,1560,1800,true]])model("authority "+label,issued<=now&&now<expires&&expires-issued>0&&expires-issued<=1800&&expires-now>=240,wanted);
 model("sparse permitted",33554433<=limits.file_bytes,true);model("old32MiB rejects sparse",33554433<=33554432,false);
 model("actual12entries fit16",12<=limits.control_entries,true);model("17entries rejected",17<=limits.control_entries,false);
 model("CPU121below180",121<=180,true);model("CPU121notbelow60",121<=60,false);
 const failures=checks.filter(x=>!x.pass),mf=models.filter(x=>!x.pass);
 return {schema:"p196.preparation-capture-fixtures.author-static-evidence.v1",status:failures.length||mf.length?"FAIL":"PASS",source_only:true,author_task:"/root/union_lean_inputs",checks,models,check_count:checks.length,model_count:models.length,failures,model_failures:mf,synthetic_render:{qualification:"Inert owned model; no genuine grant or controller.",identity:H.pin(rendered),complete_utf8:rendered,whole_inverse:true},actual_python:null,worker_execution:null,source_peer:null};
});
