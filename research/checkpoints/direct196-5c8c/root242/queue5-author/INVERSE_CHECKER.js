"use strict";
return function checkQueue5Inverse(I,H) {
  const checks=[], ck=(label,pass,detail)=>checks.push({label,pass:!!pass,...(pass?{}:{detail})});
  const eqPin=(a,b)=>a&&b&&["bytes","sha256","git_blob"].every(k=>a[k]===b[k]);
  const files=I.files;
  for(const [sha,a] of Object.entries(files)) {
    ck("whole-input-"+sha,eqPin(H.pin(a.body),a.pin)&&a.pin.git_blob===sha);
  }
  function replaceExact(text,oldWord,newWord,want,label) {
    const got=text.split(oldWord).length-1;
    ck(label+"-occurrences",oldWord.length>0&&got===want,{expected:want,actual:got});
    return text.split(oldWord).join(newWord);
  }
  const chains=[];
  for(const sha of I.deltas) {
    const d=JSON.parse(files[sha].body);
    const original=d.original||d.original_function, selected=d.selected||d.selected_function;
    const A=files[original.git_blob],B=files[selected.git_blob];
    ck("delta-original-pin-"+sha,eqPin(A.pin,original));
    ck("delta-selected-pin-"+sha,eqPin(B.pin,selected));
    let edits=d.edits;
    if(!edits && d.replacement_original) edits=[{
      old:files[d.replacement_original.git_blob].body,
      new:files[d.replacement_new.git_blob].body,occurrences:1
    }];
    let forward=A.body;
    for(let i=0;i<edits.length;i++) {
      const e=edits[i],oldWord=e.old??e.before,newWord=e.new??e.after;
      forward=replaceExact(forward,oldWord,newWord,e.occurrences??1,sha+"-forward-"+i);
    }
    ck("delta-whole-forward-"+sha,forward===B.body);
    let inverse=B.body;
    for(let i=edits.length-1;i>=0;i--) {
      const e=edits[i],oldWord=e.old??e.before,newWord=e.new??e.after;
      inverse=replaceExact(inverse,newWord,oldWord,e.occurrences??1,sha+"-inverse-"+i);
    }
    ck("delta-whole-inverse-"+sha,inverse===A.body);
    chains.push({delta:files[sha].pin,original,selected,edits:edits.length,
      whole_forward:forward===B.body,whole_inverse:inverse===A.body});
  }
  const runner=files[I.runner.git_blob].body,donor=files[I.donor_runner.git_blob].body;
  const constant=(s,name)=>s.match(new RegExp("^"+name+"=.*$","m"))?.[0];
  ck("original-LocalRun-donor-pin-literal",constant(donor,"DONOR_PIN")===constant(runner,"DONOR_PIN")&&!!constant(donor,"DONOR_PIN"));
  ck("original-stage-runner-pin-literal",constant(donor,"ORIGINAL_RUNNER_PIN")===constant(runner,"ORIGINAL_RUNNER_PIN")&&!!constant(donor,"ORIGINAL_RUNNER_PIN"));
  const localCall="obj=D.LocalRun(C,CP,source,leaf,O,providers,source_start)";
  ck("original-LocalRun-call-literal",donor.split(localCall).length===2&&runner.split(localCall).length===2);
  ck("queue3-component-once",runner.split(files[I.queue3_component.git_blob].body).length===2);
  ck("queue2-component-once",runner.split(files[I.queue2_component.git_blob].body).length===2);
  ck("queue4-component-once",runner.split(files[I.queue4_component.git_blob].body).length===2);
  return {schema:"P196_QUEUE5_COMPLETE_SOURCE_INVERSE_COMPARISONS_V1",
    status:checks.every(x=>x.pass)?"PASS_SOURCE_INVERSES_ONLY":"FINDING",
    check_count:checks.length,failed:checks.filter(x=>!x.pass).length,
    checks,chains,python:"NOT_RUN",native_calls:0,provider_replays:0,
    binary_object_fetches:0,archive_requests:0,job_log_requests:0,
    execution_authorized:false};
};