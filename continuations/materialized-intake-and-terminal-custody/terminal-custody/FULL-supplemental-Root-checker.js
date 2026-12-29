
return function(H, currentText, predecessorText) {
 const S=JSON.parse(currentText),P=JSON.parse(predecessorText),checks=[];
 const ck=(name,ok)=>{checks.push({name,pass:!!ok});if(!ok)throw Error(name)};
 const eq=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
 const records=new Map(S.records.map(r=>[r.path,r])),oldByPin=new Map(P.records.map(r=>[r.identity.git_blob,r]));
 for(const r of S.records)ck("whole current "+r.path,eq(H.pin(r.complete_utf8),r.identity));
 const C=JSON.parse(records.get("correspondence/complete-source-pairs.json").complete_utf8);
 ck("sequential ASCII offsets",C.offset_unit==="ASCII byte offsets, applied sequentially to the current intermediate body");
 function apply(s,spans,label){ck(label+" ASCII",!/[^\x00-\x7f]/.test(s));for(let i=0;i<spans.length;i++){const d=spans[i];ck(label+" position "+i,Number.isInteger(d.at)&&d.at>=0&&d.at+d.old_text.length<=s.length);ck(label+" exact input "+i,s.slice(d.at,d.at+d.old_text.length)===d.old_text);s=s.slice(0,d.at)+d.new_text+s.slice(d.at+d.old_text.length);}return s;}
 for(const p of C.pairs){
  ck(p.path+" before identity",eq(H.pin(p.before.complete_utf8),p.before.identity));
  ck(p.path+" after identity",eq(H.pin(p.after.complete_utf8),p.after.identity));
  ck(p.path+" predecessor body",oldByPin.get(p.before.identity.git_blob)?.complete_utf8===p.before.complete_utf8);
  ck(p.path+" selected current body",S.records.some(r=>r.identity.git_blob===p.after.identity.git_blob&&r.complete_utf8===p.after.complete_utf8));
  ck(p.path+" forward",apply(p.before.complete_utf8,p.forward,p.path+" forward")===p.after.complete_utf8);
  ck(p.path+" inverse",apply(p.after.complete_utf8,p.inverse,p.path+" inverse")===p.before.complete_utf8);
  ck(p.path+" inverse edits",JSON.stringify(p.inverse)===JSON.stringify(p.forward.slice().reverse().map(d=>({at:d.at,old_text:d.new_text,new_text:d.old_text}))));
 }
 const tr=C.terminal_render;
 ck("terminal before identity",eq(H.pin(tr.before.complete_utf8),tr.before.identity));ck("terminal after identity",eq(H.pin(tr.after.complete_utf8),tr.after.identity));
 ck("eight substitutions",tr.forward.length===8&&tr.inverse.length===8);
 ck("terminal forward",apply(tr.before.complete_utf8,tr.forward,"terminal forward")===tr.after.complete_utf8);
 ck("terminal inverse",apply(tr.after.complete_utf8,tr.inverse,"terminal inverse")===tr.before.complete_utf8);
 function regions(text,pattern){const ms=[...text.matchAll(pattern)];return Object.fromEntries(ms.map((m,i)=>[m[1],text.slice(m.index,ms[i+1]?.index??text.length)]));}
 const body=path=>records.get(path).complete_utf8,oldBody=path=>P.records.find(r=>r.path===path).complete_utf8;
 const f=regions(body("source/collect_native_zip.py"),/^(?:    )?def ([A-Za-z_][A-Za-z0-9_]*)\(/gm),pf=regions(oldBody("source/collect_native_zip.py"),/^(?:    )?def ([A-Za-z_][A-Za-z0-9_]*)\(/gm);
 ck("helper function names",JSON.stringify(Object.keys(f))===JSON.stringify(Object.keys(pf)));
 const changes=Object.keys(f).filter(k=>f[k]!==pf[k]);ck("only validate_inputs changed",changes.length===1&&changes[0]==="validate_inputs"&&Object.keys(f).length===33);
 for(const name of Object.keys(f).filter(k=>k!=="validate_inputs"))ck("literal helper "+name,f[name]===pf[name]);
 const t=regions(body("source/test_original_custody.py"),/^    def (test_[A-Za-z0-9_]+)\(/gm),pt=regions(oldBody("source/test_original_custody.py"),/^    def (test_[A-Za-z0-9_]+)\(/gm);
 ck("same22 method names",Object.keys(t).length===22&&JSON.stringify(Object.keys(t))===JSON.stringify(Object.keys(pt)));
 const tc=Object.keys(t).filter(k=>t[k]!==pt[k]);ck("only08 extended",tc.length===1&&tc[0].startsWith("test_08"));
 for(const name of Object.keys(t).filter(k=>!k.startsWith("test_08")))ck("literal fixture "+name,t[name]===pt[name]);
 const r=JSON.parse(body("templates/request.json")),a=r.authorization,s=a.supplemental_transfer;
 ck("inactive controls",r.enabled===false&&a.reference===null&&r.independent_source_review===null);
 ck("new1ZIP0LOG",s.maximum_supplemental_ZIP_acquisitions===1&&s.maximum_supplemental_LOG_acquisitions===0);
 ck("old scope closed",s.prior_budget_closed===true&&s.reuse_of_prior_authority===false&&s.reset_of_prior_budget===false);
 ck("cumulative2ZIP1LOG",a.original_zip_prior_acquisitions===1&&a.maximum_original_zip_acquisitions===2&&s.cumulative_maximum_original_LOG_acquisitions===1);
 ck("fixed target",r.input.run_id===52441574576&&r.input.attempt===1&&r.input.job_id===162225651832&&r.input.controller==="bae9e5842ea58076f1ebaaca102e8846daa67429");
 ck("fixed archive",r.input.artifact.id===18129955145&&r.input.artifact.bytes===3418570&&r.input.artifact.sha256==="2ad0069c131996429921e65e7a2debab706d1c6c1ab7647f2e095ac084d963bf");
 ck("failure retained",r.input.run_conclusion==="failure"&&r.input.job_conclusion==="failure"&&r.input.expected_steps.length===21&&r.input.expected_steps[11].conclusion==="failure"&&r.input.expected_steps[12].conclusion==="skipped"&&r.input.expected_steps[13].conclusion==="skipped");
 ck("member count unassumed",r.limits.regular_members===null);
 ck("finite profile",r.limits.entries===128&&r.limits.expanded_bytes===67108864&&r.limits.member_bytes===16777216&&r.limits.work_seconds===480&&r.limits.total_seconds===660);
 const b=r.input.opaque_original_backup;ck("inert backup",b.enabled===false&&b.retention_days===1&&b.git_export_authorized===false&&b.native_acceptance_authorized===false);
 ck("current ownership",a.current_executor==="301"&&a.current_fence===31&&a.assembly_fence===29);
 return {schema:"p196.native-supplemental.Root-independent-source-checks.v1",checks,passed:checks.length,failed:0,pairs:C.pairs.length,forward_spans:C.pairs.reduce((n,p)=>n+p.forward.length,0),inverse_spans:C.pairs.reduce((n,p)=>n+p.inverse.length,0),terminal_spans:8,literal_functions:32,literal_fixture_methods:21,changed_fixture:tc[0],Python_execution:null,actual_custody:null};
};
