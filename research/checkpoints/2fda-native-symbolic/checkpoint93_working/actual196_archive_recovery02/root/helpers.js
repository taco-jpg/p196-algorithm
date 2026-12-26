function(){
 const pin=eval("("+load("rootTextPinsFastHelper")+")"),hash=eval("("+load("rootGitTreeHashHelper")+")"),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),records=load("actual196ArchiveRecovery02Records"),outer=load("actual196ArchiveRecovery02OuterIntake"),p=load("actual196ArchiveRecovery02Pins"),m=load("actual196ArchiveRecovery02Manifest"),d=load("actual196ArchiveRecovery02FinalDeployment"),w=load("actual196ArchiveRecovery02Depth2WorkflowBody"),r=load("actual196ArchiveRecovery02ReaderBody"),checks=[];
 const ck=(name,pass,evidence)=>{checks.push({name,pass:!!pass,evidence});if(!pass)throw Error(name);};
 const rec=s=>{const a=Object.entries(records).filter(([k])=>k.endsWith(s));if(a.length!==1)throw Error("Record "+s);return a[0][1];};
 const rows=t=>t.tree.map(x=>({path:x.path,mode:x.mode,type:x.type,sha:x.sha}));
 const get=(stage,n)=>load("actual196ArchiveRecovery02Tree_"+stage+"_"+n);
 let bytes=0;for(const[path,x]of Object.entries(records)){const q=pin(x.body);ck("record:"+path,["blob","sha256","bytes"].every(k=>q[k]===x.pin[k]),q);bytes+=q.bytes;}
 ck("complete-record-set",Object.keys(records).length===29&&bytes===outer.decoded_text_bytes&&bytes===3014622,{records:29,bytes});
 const sourceReview=load("actual196ArchiveRecovery02IndependentSourceReview"),sourceAudit=load("actual196ArchiveRecovery02IndependentSourceAudit");
 for(const[name,key]of [["intake","SourceIntake"],["reader","Reader"],["manifest","Manifest"],["reader_delta","ReaderDelta"],["full_audit","IndependentSourceAudit"],["helpers","IndependentSourceHelpers"]]){
  ck("independent-source-binding:"+name,["blob","sha256","bytes"].every(k=>sourceReview[name][k]===load("actual196ArchiveRecovery02"+key+"Pins")[k]),sourceReview[name]);
 }
 ck("complete-independent-source-review",sourceReview.status==="COMPLETE_INDEPENDENT_SOURCE_DATA_PASS_FINAL_WRAPPER_SEPARATE"&&sourceReview.findings.length===0&&sourceReview.check_count===1927&&sourceAudit.check_count===1927&&Object.values(sourceAudit.sections).every(x=>x.checks.every(c=>c.pass===true)),{checks:1927,sections:sourceReview.section_counts});
 const delta=(name,before,after,x)=>{
  ck(name+":baseline",["blob","sha256","bytes"].every(k=>pin(before)[k]===x.baseline[k]),x.baseline);
  ck(name+":successor",["blob","sha256","bytes"].every(k=>pin(after)[k]===x.successor[k]),x.successor);
  let current=before,edits=[];
  for(const g of x.groups){const positions=[];let k=0;for(;;){const j=current.indexOf(g.before,k);if(j<0)break;positions.push(j);k=j+g.before.length;}
   ck(name+":occurrences:"+g.name,positions.length===g.occurrences,{expected:g.occurrences,observed:positions.length});
   const afterPositions=positions.map((p,j)=>p+j*(g.after.length-g.before.length));current=current.split(g.before).join(g.after);edits.push({g,afterPositions});
  }
  ck(name+":full-forward",current===after,{groups:x.groups.length,occurrences:x.groups.reduce((a,g)=>a+g.occurrences,0)});
  for(const e of edits.reverse())for(const at of e.afterPositions.reverse()){ck(name+":reverse-span:"+e.g.name+":"+at,current.slice(at,at+e.g.after.length)===e.g.after,{offset:at});current=current.slice(0,at)+e.g.before+current.slice(at+e.g.after.length);}
  ck(name+":full-reverse",current===before,"All unaffected bytes exact.");
 };
 delta("reader-delta",rec("authority/original01_reader.py").body,r,load("actual196ArchiveRecovery02ReaderDelta"));
 delta("workflow-delta",rec("authority/original01_workflow.yml").body,load("actual196ArchiveRecovery02WorkflowBody"),load("actual196ArchiveRecovery02WorkflowDelta"));
 const jdelta=(name,beforeBody,afterBody,x)=>{
  const a=JSON.parse(beforeBody),b=JSON.parse(afterBody);let c=JSON.parse(beforeBody);
  ck(name+":baseline",["blob","sha256","bytes"].every(k=>pin(beforeBody)[k]===x.baseline[k]),x.baseline);
  ck(name+":successor",["blob","sha256","bytes"].every(k=>pin(afterBody)[k]===x.successor[k]),x.successor);
  const changed=Object.keys({...a,...b}).filter(k=>!same(a[k],b[k])||Object.hasOwn(a,k)!==Object.hasOwn(b,k)).sort();
  ck(name+":changed-key-set",same(changed,x.changed_fields.map(z=>z.key).sort()),changed);
  for(const z of x.changed_fields){ck(name+":field:"+z.key,Object.hasOwn(a,z.key)===z.before_present&&Object.hasOwn(b,z.key)===z.after_present&&(!z.before_present||same(a[z.key],z.before))&&(!z.after_present||same(b[z.key],z.after)),{before_present:z.before_present,after_present:z.after_present});if(z.after_present)c[z.key]=z.after;else delete c[z.key];}
  const ordered=Object.fromEntries(Object.keys(b).map(k=>[k,c[k]]));
  ck(name+":exact-forward",JSON.stringify(ordered,null,2)+"\n"===afterBody,"Exact full serialized current document.");
  for(const z of [...x.changed_fields].reverse()){if(z.before_present)c[z.key]=z.before;else delete c[z.key];}
  const reversed=Object.fromEntries(Object.keys(a).map(k=>[k,c[k]]));
  ck(name+":exact-reverse",JSON.stringify(reversed,null,2)+"\n"===beforeBody,"Exact original serialized document.");
  const unchanged=Object.keys(a).filter(k=>!changed.includes(k));
  ck(name+":unchanged-fields",unchanged.every(k=>same(a[k],b[k]))&&unchanged.length===x.unchanged_fields.length,{count:unchanged.length});
 };
 jdelta("manifest-delta",rec("authority/original01_manifest.json").body,load("actual196ArchiveRecovery02ManifestBody"),load("actual196ArchiveRecovery02ManifestDelta"));
 jdelta("pins-delta",rec("authority/original01_hosted_pins.json").body,load("actual196ArchiveRecovery02PinsBody"),load("actual196ArchiveRecovery02PinsDelta"));
 const baseWorkflow=load("actual196ArchiveRecovery02WorkflowBody");
 ck("depth2-exact-single-token",(baseWorkflow.match(/fetch-depth: 0/g)||[]).length===1&&w===baseWorkflow.replace("fetch-depth: 0","fetch-depth: 2")&&w.replace("fetch-depth: 2","fetch-depth: 0")===baseWorkflow,{before:pin(baseWorkflow),after:pin(w),same_bytes:pin(w).bytes===pin(baseWorkflow).bytes});
 for(const[rel,q]of Object.entries(p.controls)){const x=records[p.application_path+"/"+rel];ck("control:"+rel,!!x&&["blob","sha256","bytes"].every(k=>q[k]===x.pin[k])&&q.mode===292,q);}
 ck("control-set-complete",Object.keys(p.controls).length===27&&p.control_count===27&&Object.keys(records).filter(k=>k.startsWith(p.application_path+"/")).length===28,"27 controls plus pins; no additional application leaves.");
 ck("outer-source-identities",p.reader_source_sha256===pin(r).sha256&&p.recovery_manifest_sha256===pin(load("actual196ArchiveRecovery02ManifestBody")).sha256&&w.includes("HOSTED_PINS_SHA256: "+pin(load("actual196ArchiveRecovery02PinsBody")).sha256),"Full reader, manifest, and pins bindings.");
 const mapCertificate=load("actual196ArchiveRecovery02DeploymentMaps");
 for(const stage of ["parent","proposed"])for(const cert of mapCertificate[stage+"_maps"]){const t=get(stage,cert.name);const expected=stage==="parent"?rows({tree:cert.tree}):cert.entries;ck("direct-map:"+stage+":"+cert.name,t.sha===cert.sha&&!t.truncated&&hash(t.tree)===t.sha&&same(rows(t),expected),{sha:t.sha,entries:t.tree.length});}
 for(const n of ["workflows","github","root"]){const t=get("depth2",n);ck("depth2-map:"+n,!t.truncated&&hash(t.tree)===t.sha&&t.sha===d[n],{sha:t.sha,entries:t.tree.length});}
 const appLeaves=Object.entries(records).filter(([k])=>k.startsWith(p.application_path+"/")).map(([k,v])=>({path:k.slice(p.application_path.length+1),blob:v.pin.blob,bytes:v.pin.bytes,mode:"100644"})),app=eval("("+load("cp74ComputeTreeHelper")+")")(appLeaves);
 ck("application-all-leaves",app.root===d.application&&app.leaf_count===28&&app.directory_count===2,{root:app.root,leaves:app.leaf_count,directories:app.directory_count});
 const effective=n=>["root","github","workflows"].includes(n)?get("depth2",n):get("proposed",n);
 for(const[n,path,sha]of [["application","authority",d.authority],["ci",p.application_path.split("/").pop(),d.application],["research","ci",d.ci],["root","research",d.research],["github","workflows",d.workflows],["root",".github",d.github]])ck("deployment-child:"+n+"/"+path,effective(n).tree.some(x=>x.path===path&&x.sha===sha&&x.type==="tree"&&x.mode==="040000"),sha);
 ck("final-workflow-leaf",effective("workflows").tree.some(x=>x.path===p.workflow_path.split("/").pop()&&x.sha===pin(w).blob&&x.mode==="100644"),pin(w));
 for(const[n,omits]of [["root",["research",".github"]],["research",["ci"]],["ci",[p.application_path.split("/").pop()]],["github",["workflows"]],["workflows",[p.workflow_path.split("/").pop()]]])ck("parent-siblings-preserved:"+n,same(rows(effective(n)).filter(x=>!omits.includes(x.path)),rows(get("parent",n)).filter(x=>!omits.includes(x.path))),{changed:omits});
 ck("new-paths-absent-at-parent",!get("parent","ci").tree.some(x=>x.path===p.application_path.split("/").pop())&&!get("parent","workflows").tree.some(x=>x.path===p.workflow_path.split("/").pop()),"Both new source paths absent.");
 const exclusions=JSON.parse(rec("authority/parent_workflow_exclusions.json").body),oldAudit=JSON.parse(rec("authority/original01_root_audit.json").body);
 ck("all-existing-workflows-accounted",exclusions.rows.length===31&&get("parent","workflows").tree.length===31&&exclusions.workflow_tree===get("parent","workflows").sha,"31 current leaves.");
 for(const x of exclusions.rows){const original=oldAudit.checks.find(z=>z.name==="old-workflow-excludes:"+x.path),isOriginal=x.path==="research-2fda-hosted-actual196-archive-recovery01.yml";ck("old-workflow-excludes:"+x.path,get("parent","workflows").tree.some(y=>y.path===x.path&&y.sha===x.blob)&&x.literal_push_branches.length>0&&x.literal_push_branches.every(z=>z!==p.branch&&!/[*?![\]]/.test(z))&&(isOriginal?x.blob===pin(rec("authority/original01_workflow.yml").body).blob&&rec("authority/original01_workflow.yml").body.includes("branches: ["+x.literal_push_branches[0]+"]"):original?.pass===true&&original.evidence.blob===x.blob&&same(original.evidence.branches,x.literal_push_branches)),{blob:x.blob,branches:x.literal_push_branches,source_authority:isOriginal?"original01 workflow full body":"exact earlier Root671 check"});}
 const literalChecks=[
 ["branch-push-only",'"on":\n  push:\n    branches: ['+p.branch+']'],
 ["source-path-filter","- '"+p.application_path+"/**'"],
 ["workflow-path-filter","- '"+p.workflow_path+"'"],
 ["parent-commit","EXPECTED_PARENT: "+p.parent.commit],
 ["one-original-attempt",'test "$GITHUB_RUN_ATTEMPT" = "1"'],
 ["parent-history","git rev-parse \"$GITHUB_SHA^\""],
 ["pins-regular-hash",'need(not pp.is_symlink() and sha(pp)==os.environ["HOSTED_PINS_SHA256"])'],
 ["readonly-controls","q.chmod(0o444)"],
 ["readonly-pins","pp.chmod(0o444)"],
 ["exact-controls",'need(actual==set(p["controls"])|{"hosted_pins.json"})'],
 ["no-symlinks",'need(all(not q.is_symlink() for q in entries))'],
 ["scope69",'p["recovery_pairs"]==69'],
 ["fresh-report-dir","Path(report).mkdir(parents=True,exist_ok=False)"],
 ["single-token","GH_TOKEN: ${{ github.token }}"],
 ["report-upload","path: ${{ env.REPORT_RELATIVE_PATH }}/"],
 ["report-only-stage",'git add -- "$report"'],
 ["protected-source",'git diff --exit-code "$GITHUB_SHA" -- lean tools .github research/ci'],
 ["same-branch-ancestor",'git merge-base --is-ancestor "$GITHUB_SHA" FETCH_HEAD'],
 ["same-branch-no-source-change",'git diff --exit-code "$GITHUB_SHA" FETCH_HEAD -- lean tools .github research/ci'],
 ["explicit-upstream-rebase","git rebase FETCH_HEAD"],
 ["same-branch-push",'git push origin "HEAD:refs/heads/$EXPECTED_BRANCH"']
 ];for(const[name,s]of literalChecks)ck("workflow:"+name,w.includes(s),s);
 ck("one-job-two-data-commands",Array.from(w.matchAll(/^  [A-Za-z0-9_]+:\n    runs-on:/gm)).length===1&&(w.match(/recover_original_archives.py" download/g)||[]).length===1&&(w.match(/recover_original_archives.py" recover/g)||[]).length===1,"One job, one download and one recover command.");
 ck("bounded-workflow",w.includes("timeout-minutes: 45")&&w.includes("timeout-minutes: 24")&&w.includes("timeout-minutes: 15"),{job_minutes:45,download_minutes:24,recover_minutes:15});
 ck("trigger-isolation",!/\b(workflow_dispatch|schedule|workflow_run|pull_request)\s*:/.test(w)&&!w.slice(0,w.indexOf("permissions:")).includes(p.report_prefix),"Report-only push excluded; no alternate trigger.");
 ck("data-only-reader",!/\b(subprocess|Popen|extractall)\b|os\.(system|execv|spawn)|\beval\s*\(|\bexec\s*\(/.test(r),"Complete 20-group derivative reviewed; inherited nonexecution model preserved.");
 ck("no-new-proof-or-admission",p.execution.proof_invocations===0&&p.execution.accepted_rebuilds===0&&p.execution.accepted_admission_delta===0,"Data recovery only.");
 ck("single-original-transport",p.archive_count===1&&m.counts.by_archive.A6===69&&p.transport.network_retries===0&&p.transport.storage_redirects===0&&p.transport.storage_credential_forwarding===false,"Only previously verified original A6; no permission retry or credential forwarding.");
 ck("exact69-selection",m.targets.length===69&&m.counts.original01_recovered_pairs_excluded===62&&m.counts.existing_exporter_pairs===6&&m.counts.known_trace_records===60&&m.counts.optional_unpinned_trace_records===9&&m.counts.unknown_prior_object_sizes===9,m.counts);
 ck("historical-claims-preserved",p.observed_selected_hash_matches_claimed===false&&m.targets.filter(x=>x.historical_authority_archive==="Gate12").length===68,"Inventory observation is not raw member verification. Runtime checks still mandatory.");
 ck("root-parent-consistency",p.parent.commit==="0d4a67650dec043844b38e525e7cc722bd09aafa"&&p.parent.root_tree===get("parent","root").sha&&outer.parent.commit===p.parent.commit&&d.parent.commit===p.parent.commit,p.parent);
 return checks;
}
