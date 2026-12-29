function reviewTransport01(F,I,actual,H){
 const checks=[],ck=(name,pass)=>checks.push({name,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),count=(s,x)=>s.split(x).length-1,pin=H.fingerprint;
 const P=JSON.parse(F["EXACT_PATCH.json"]),report=JSON.parse(F["AUTHOR_REPORT.json"]),binding=JSON.parse(F["original237/RUN_BINDING.json"]);
 ck("26 indexed whole bodies",I.members.length===26&&Object.keys(F).length===26);
 for(const row of I.members){const got=pin(F[row.path]);ck("whole pin "+row.path,["bytes","sha256","git_blob_sha1"].every(k=>got[k]===row[k]));}
 ck("actual237 head runner exact",actual.runner.text===F["baseline/237/HOSTED_RUNNER.py"]);
 ck("actual237 head workflow exact",actual.workflow.text===F["baseline/237/HOSTED_WORKFLOW.yml.txt"]);
 ck("actual237 fixed run head binding",binding.run_id===52611986135&&binding.job_id===162804299249&&binding.head==="a889671cb974d21431ca7f0bc69aabcfc1ab227d");
 ck("actual237 observed429 traceback",F["original237/ACTUAL_JOB_STDOUT.log"].includes("urllib.error.HTTPError: HTTP Error 429: Too Many Requests")&&F["original237/ACTUAL_JOB_STDOUT.log"].includes("self.restore_providers(objects)"));
 ck("uploaded archive digest and identity corroborated",F["original237/ACTUAL_JOB_STDOUT.log"].includes(binding.artifact_sha256)&&F["original237/ACTUAL_JOB_STDOUT.log"].includes("Artifact ID "+binding.artifact_id)&&F["original237/ACTUAL_JOB_STDOUT.log"].includes("Final size is "+binding.artifact_bytes+" bytes"));
 for(const scope of ["237","240diag1"]){
  const p=P[scope],oldr=F["baseline/"+scope+"/HOSTED_RUNNER.py"],newr=F["candidate/"+scope+"/HOSTED_RUNNER.py"],oldw=F["baseline/"+scope+"/HOSTED_WORKFLOW.yml.txt"],neww=F["candidate/"+scope+"/HOSTED_WORKFLOW.yml.txt"],oldt=F["baseline/"+scope+"/ACTIVATION.TEMPLATE.json"],newt=F["candidate/"+scope+"/ACTIVATION.TEMPLATE.json"],oldi=F["baseline/"+scope+"/INPUT_BINDINGS.json"],newi=F["candidate/"+scope+"/INPUT_BINDINGS.json"];
  ck(scope+" exactly four changed files",eq(p.changed_files.map(x=>x.path),["HOSTED_RUNNER.py","HOSTED_WORKFLOW.yml.txt","ACTIVATION.TEMPLATE.json","INPUT_BINDINGS.json"]));
  for(const row of p.changed_files){ck(scope+" before pin "+row.path,eq(pin(F["baseline/"+scope+"/"+row.path]),row.before));ck(scope+" after pin "+row.path,eq(pin(F["candidate/"+scope+"/"+row.path]),row.after));}
  ck(scope+" prior genuine peer pin",eq(pin(F["baseline/"+scope+"/CURRENT_CONTROL_REVIEW.json"]),p.baseline_peer));
  ck(scope+" prior descriptor pin",eq(pin(F["baseline/"+scope+"/CONTROL_DESCRIPTOR.json"]),p.baseline_descriptor));
  ck(scope+" two runner spans",p.runner_spans.length===2);
  let fw=oldr,iv=newr;
  p.runner_spans.forEach((g,i)=>{ck(scope+" runner forward occurrence "+i,count(fw,g.before)===1);fw=fw.replace(g.before,g.after);});
  [...p.runner_spans].reverse().forEach((g,i)=>{ck(scope+" runner inverse occurrence "+i,count(iv,g.after)===1);iv=iv.replace(g.after,g.before);});
  ck(scope+" whole runner forward",fw===newr);ck(scope+" whole runner inverse",iv===oldr);
  ck(scope+" import additions exact",p.runner_spans[0].before==="import urllib.request\n"&&p.runner_spans[0].after==="import email.utils\nimport urllib.error\nimport urllib.request\n");
  ck(scope+" exact shared download body",p.runner_spans[1].after===F["DOWNLOAD_METHOD.py.txt"]&&count(newr,F["DOWNLOAD_METHOD.py.txt"])===1);
  const wr=p.workflow_replacements;ck(scope+" workflow pin twice",wr.exact_count===2&&count(oldw,wr.before)===2&&count(neww,wr.after)===2&&wr.before===pin(oldr).sha256&&wr.after===pin(newr).sha256);
  ck(scope+" whole workflow forward",oldw.split(wr.before).join(wr.after)===neww);ck(scope+" whole workflow inverse",neww.split(wr.after).join(wr.before)===oldw);
  const ot=JSON.parse(oldt),nt=JSON.parse(newt),oi=JSON.parse(oldi),ni=JSON.parse(newi);
  ck(scope+" two declared template fields",eq(p.template_fields,["approved_runner_sha256","approved_workflow_sha256"]));
  const tf=JSON.parse(oldt);tf.approved_runner_sha256=pin(newr).sha256;tf.approved_workflow_sha256=pin(neww).sha256;
  ck(scope+" whole template forward",JSON.stringify(tf,null,2)+"\n"===newt);
  const ti=JSON.parse(newt);ti.approved_runner_sha256=pin(oldr).sha256;ti.approved_workflow_sha256=pin(oldw).sha256;
  ck(scope+" whole template inverse",JSON.stringify(ti,null,2)+"\n"===oldt);
  ck(scope+" three declared input fields",eq(p.input_pin_fields,["runner","workflow","activation_template"]));
  const inf=JSON.parse(oldi);for(const[k,t]of [["runner",newr],["workflow",neww],["activation_template",newt]])inf.pins[k]=pin(t);
  ck(scope+" whole input forward",JSON.stringify(inf,null,2)+"\n"===newi);
  const ini=JSON.parse(newi);for(const[k,t]of [["runner",oldr],["workflow",oldw],["activation_template",oldt]])ini.pins[k]=pin(t);
  ck(scope+" whole input inverse",JSON.stringify(ini,null,2)+"\n"===oldi);
  for(const[k,t]of [["runner",newr],["workflow",neww],["activation_template",newt]])ck(scope+" current input pin "+k,eq(ni.pins[k],pin(t)));
  ck(scope+" targets providers resources unchanged",oldr.slice(oldr.indexOf("REPOSITORY ="),oldr.indexOf("class VerificationError"))===newr.slice(newr.indexOf("REPOSITORY ="),newr.indexOf("class VerificationError")));
  ck(scope+" all preceding code unchanged except imports",oldr.slice(0,oldr.indexOf("    def download("))===newr.slice(0,newr.indexOf("    def download(")).replace(p.runner_spans[0].after,p.runner_spans[0].before));
  ck(scope+" all following stage parser helper finalization unchanged",oldr.slice(oldr.indexOf("    def native_environment("))===newr.slice(newr.indexOf("    def native_environment(")));
  ck(scope+" activation still disabled and fresh pins null",nt.enabled===false&&nt.activation_id===null&&nt.current_control_review_pin===null&&nt.approved_task_id===null);
  ck(scope+" old authority and accounting exact",eq(ot.task,nt.task)&&eq(ot.prior_accounting,nt.prior_accounting)&&eq(oi.authority,ni.authority)&&eq(oi.accounting,ni.accounting));
  ck(scope+" wrapper750 reserve30 exact",newr.includes("RUNNER_BUDGET_NS = 750 * 10**9")&&newr.includes("FINAL_RESERVE_NS = 30 * 10**9"));
 }
 const d=F["DOWNLOAD_METHOD.py.txt"];
 ck("global shared report-backed budget",d.includes('budget = self.report.setdefault("transport_rate_limit", {')&&count(d,'budget = self.report.setdefault')===1);
 ck("two retries90seconds reserved cap",d.includes('"maximum_retries": 2, "maximum_reserved_wait_ns": 90 * 10**9'));
 ck("only429 retry eligible",d.includes('if error.code != 429 or budget["retries_started"] >= budget["maximum_retries"]:\n                        raise'));
 ck("response-open HTTPError boundary",d.includes('try:\n                    response = urllib.request.urlopen(request, timeout=timeout)\n                except urllib.error.HTTPError as error:'));
 ck("body transfer outside retry loop",d.indexOf('with response, destination.open("xb") as out:')>d.indexOf('attempt.update({"status": "OPENED"')&&count(d,"response.read(CHUNK)")===1&&count(d,"continue\n")===1);
 ck("same URL and headers on each retry",d.includes('request = urllib.request.Request(url, headers={"User-Agent": "P196-pinned-public-verification"})'));
 ck("original permitted origins unchanged",d.includes('"https://raw.githubusercontent.com/"')&&d.includes('"https://github.com/leanprover/"')&&d.includes('"https://codeload.github.com/leanprover/"'));
 ck("30/60 fallback uses cumulative counter",d.includes('delay_seconds = 30 * (2 ** budget["retries_started"])'));
 ck("valid delta seconds not shortened",d.includes('if re.fullmatch(r"[0-9]+", retry_after.strip()):')&&d.includes('delay_seconds = max(delay_seconds, int(retry_after.strip()))'));
 ck("HTTP date timezone and upward rounding",d.includes("date = email.utils.parsedate_to_datetime(retry_after)")&&d.includes("if date.tzinfo is None:")&&d.includes('delay_seconds = max(delay_seconds, int(max(0.0, date.timestamp() - time.time())) + 1)'));
 ck("invalid date fallback explicitly labeled",d.includes('except (TypeError, ValueError, OverflowError):\n                                attempt["retry_after_parse"] = "INVALID_HEADER_FALLBACK_BACKOFF"'));
 ck("reserve checked before wait committed",d.indexOf('budget["reserved_wait_ns"] + delay_ns > budget["maximum_reserved_wait_ns"]')<d.indexOf('budget["retries_started"] += 1')&&d.indexOf('budget["retries_started"] += 1')<d.indexOf("wait_begin = time.monotonic_ns()"));
 ck("insufficient budget aborts without short wait",d.includes('self.remaining() <= FINAL_RESERVE_NS + delay_ns + 5 * 10**9')&&d.includes('attempt["retry_disposition"] = "NO_RETRY_INSUFFICIENT_CUMULATIVE_BUDGET"\n                        raise'));
 ck("lease check within each one-second wait slice",d.includes('while time.monotonic_ns() - wait_begin < delay_ns:\n                            self.check_lease()')&&d.includes("time.sleep(min(1.0, remaining_wait / 10**9))"));
 ck("next open rechecks lease and setup budget",d.includes('while True:\n                self.check_lease()\n                require(self.remaining() > FINAL_RESERVE_NS + 5 * 10**9'));
 ck("per-open timeout original ceiling preserved",d.includes('timeout = max(1, min(60, int((self.remaining() - FINAL_RESERVE_NS) / 10**9)))'));
 ck("actual waits and elapsed charges recorded",d.includes('attempt["actual_wait_ns"] = actual_wait')&&d.includes('budget["actual_wait_ns"] += actual_wait')&&d.includes('row["elapsed_ns"] = time.monotonic_ns() - begin'));
 ck("body hash size fsync and terminal status retained",d.includes("require(count <= max_bytes")&&d.includes("h.update(chunk)")&&d.includes("os.fsync(out.fileno())")&&d.includes('row.update({"status": "COMPLETE", "bytes": count, "sha256": h.hexdigest()})'));
 ck("cancellation not swallowed",!d.includes("except BaseException")&&!d.includes("except Exception")&&d.includes("finally:\n                        actual_wait"));
 ck("original237 whole receipt and cost pending",report.original_observation.whole_receipt_status==="PENDING_ORIGINAL_DATA_RECOVERY"&&report.original_observation.cost==="UNKNOWN_NOT_ZERO");
 ck("10079 observation preserves exactnull70705unknown",report.known_lower_observation==="10079.3593904939926"&&report.exact_total===null&&report.old70705==="INTERRUPTED_UNKNOWN"&&report.unknown_remainder==="UNQUANTIFIED");
 ck("current candidate review and activation unset",report.activation===null&&report.current_peer===null);
 return {schema:"p196-audit-shared-http429-current-focused-comparisons-v1",status:checks.every(x=>x.pass)?"PASS":"FINDING",count:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),checks,execution:{native:0,controller:0,helper:0,provider:0,old_suites:0,HTTP_requests_from_candidate:0,artifact_API:0,ref_mutation:0},qualification:"Pure DATA comparisons and current source reading. The candidate Python implementation and actual retries were not executed. Existing bootstrap retry policy remains unchanged and separate from the new shared Run.download budget."};
}
