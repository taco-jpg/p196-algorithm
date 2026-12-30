function reviewAuthorityTransport(p,H){
 const files=load(p+"_auth_files"),get=n=>files.find(f=>f.path===n).content,d=load(p+"_auth_delta"),fp=H.fingerprint,eq=(x,y)=>H.canon(x)===H.canon(y),checks=[],C=(name,v)=>{checks.push({name,pass:!!v});store(p+"_auth_review_partial",checks);if(!v)throw Error(name);};
 for(const f of files)C("Whole current file "+f.path,eq(fp(f.content),f.pin));
 const runner=get("HOSTED_RUNNER.py"),workflow=get("HOSTED_WORKFLOW.yml.txt"),tt=get("ACTIVATION.TEMPLATE.json"),template=JSON.parse(tt),br=load(p+"_before_auth_runner"),bw=load(p+"_before_auth_workflow"),bt=load(p+"_before_auth_template"),base=JSON.parse(bt);
 function change(body,groups,reverse){for(const g of reverse?[...groups].reverse():groups){const old=reverse?g.new_text:g.old_text,next=reverse?g.old_text:g.new_text;C("Exact span "+(reverse?"reverse ":"forward ")+g.label,body.split(old).length-1===g.occurrences);body=body.split(old).join(next);}return body;}
 for(const [key,oldBody,newBody] of [["runner",br,runner],["workflow",bw,workflow],["template",bt,tt]]){C("Prior whole "+key,eq(fp(oldBody),d[key].old));C("Current whole "+key,eq(fp(newBody),d[key].new));}
 C("Exact forward runner and preserved complement",change(br,d.runner.groups,false)===runner);
 C("Exact inverse runner",change(runner,d.runner.groups,true)===br);
 C("Exact forward workflow",change(bw,d.workflow.groups,false)===workflow);
 C("Exact inverse workflow",change(workflow,d.workflow.groups,true)===bw);
 const allowed=["/status","/approved_runner_sha256","/approved_workflow_sha256","/qualification","/current_authority_transport"];
 C("Only five reviewed metadata fields",eq(d.template.forward.map(x=>x.path),allowed));
 function patch(raw,ops,orders){let obj=JSON.parse(raw);for(const op of ops){if(!/^\/[A-Za-z_0-9]+$/.test(op.path))throw Error("unexpected patch depth");const k=op.path.slice(1);if(op.op==="remove")delete obj[k];else if(["add","replace"].includes(op.op))obj[k]=op.value;else throw Error("patch");}
 for(const order of orders){if(order.path!=="")throw Error("order depth");if(!eq([...order.keys].sort(),Object.keys(obj).sort()))throw Error("order keys");obj=Object.fromEntries(order.keys.map(k=>[k,obj[k]]));}return JSON.stringify(obj,null,2)+"\n";}
 C("Exact forward whole template",patch(bt,d.template.forward,d.template.forward_orders)===tt);
 C("Exact inverse whole template",patch(tt,d.template.inverse,d.template.inverse_orders)===bt);
 C("Retained genuine prior current review",eq(fp(load(p+"_genuine_peer_text")),d.baseline_genuine_review));
 C("Source contract exact",eq(template.current_source_authority,base.current_source_authority));
 C("All targets and ordered query gates exact",runner.match(/^TARGETS = .+$/m)[0]===br.match(/^TARGETS = .+$/m)[0]&&eq(d.unchanged.targets,load(p+"_targets")[0]));
 C("Provider and limits exact",eq(template.expected_provider_counts,base.expected_provider_counts)&&eq(template.closed_manifest_pin,base.closed_manifest_pin)&&template.physical_custody_sha256===base.physical_custody_sha256&&eq(template.limits,base.limits)&&template.runner_budget_seconds===base.runner_budget_seconds);
 C("Claim and ACT unchanged",template.claim_path===base.claim_path&&template.activation_path===base.activation_path);
 C("No operative authority",template.enabled===false&&template.owner_authorization===null&&template.approved_preparation_commit===null&&template.activation_id===null&&template.current_control_review_pin===null);
 const helper=d.runner.groups[0].new_text;
 C("Single reviewed helper only",d.runner.groups.length===1&&eq(fp(helper),template.current_authority_transport.helper)&&fp(helper).git_blob_sha1==="77e3fbe34690ae87cef279c9b8a01227575a03e4");
 C("Read-only official job token",workflow.includes("permissions:\n  contents: read")&&workflow.includes("P196_AUTHORITY_TOKEN: ${{ secrets.GITHUB_TOKEN }}")&&!/\b(?:contents|actions|issues|pull-requests): write\b/.test(workflow));
 C("Serialized noncanceling owner job unchanged",workflow.includes("group: p196-owner-native-verification-v1")&&workflow.includes("cancel-in-progress: false"));
 C("Token only exact API origin",helper.includes('url.startswith("https://api.github.com/repos/" + REPOSITORY + "/")')&&helper.includes('if api_read:\n            token = os.environ.get("P196_AUTHORITY_TOKEN")'));
 C("No credential redirects",helper.includes("class NoAuthorityRedirect")&&helper.includes("return None")&&helper.includes("build_opener(NoAuthorityRedirect())"));
 C("GET and bounded response integrity",helper.includes('method="GET"')&&helper.includes('response.status == 200 and not response.headers.get("Link")')&&helper.includes("len(raw) <= maximum and time.monotonic() < authority_deadline"));
 C("Only bounded rate-limit retries",helper.includes("for attempt in range(3)")&&helper.includes("rate_limited and attempt < 2")&&helper.includes('code == 429 or (code == 403'));
 C("Server directed reset honored",helper.includes('if retry_after is not None:')&&helper.includes('if remaining_header == "0":')&&helper.includes("delay = max(delay, int(reset_header.strip()) - time.time())"));
 C("Secondary backoff and unchanged hard deadline",helper.includes("delay = 60.0 * (2 ** attempt)")&&helper.includes("delay + 1.0 < remaining")&&br.includes("authority_deadline = time.monotonic() + 80")&&runner.includes("authority_deadline = time.monotonic() + 80"));
 C("Token absent from native environment",runner.includes('env = {key: os.environ[key] for key in ("HOME", "LANG", "LC_ALL", "TMPDIR", "TZ")')&&!runner.slice(runner.indexOf("    def native_environment"),runner.indexOf("    def native_environment")+1500).includes("P196_AUTHORITY_TOKEN"));
 const begin=runner.indexOf("def validate_owner_authorization("),end=runner.indexOf("\ndef validate_activation",begin);C("Published guard equals exact operative guard",get("OWNER_AUTHORITY_GUARD.py")===runner.slice(begin,end+1));
 return{status:"PASS_GENUINE_CURRENT_AUTHENTICATED_TRANSPORT_REVIEW",checks,current_comparisons:checks.length,source:H.fingerprint(load(p.replace("owner","source"))),retained_review:d.baseline_genuine_review,baseline_preparation:d.baseline_preparation,runner:fp(runner),workflow:fp(workflow),template:fp(tt),helper:fp(helper),source_reexecuted:false,provider_reexecuted:false,old_authority_fixtures_repeated:false,native_started:false,scope:"Only authenticated repository GET transport and bounded compliant backoff changed; source, claims, targets, provider bytes, gates and all authority predicates outside the reader remain exact."};
}