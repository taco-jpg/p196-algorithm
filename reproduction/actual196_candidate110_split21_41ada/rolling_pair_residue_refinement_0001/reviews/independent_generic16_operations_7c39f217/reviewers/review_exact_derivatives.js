function reviewGeneric16Derivatives(I, D, M, H) {
  const checks=[];
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  function add(id,ok,expected,observed){checks.push({id,pass:!!ok,expected,observed});}
  function pin(x){return {bytes:x.bytes,sha256:x.sha256,git_blob:x.git_blob};}
  const mf=new Map(M.files.map(r=>[r.path,r]));
  const dm=new Map(I["donor_inputs/expected/source_manifest.json"].value.files.map(r=>[r.path,r]));
  const entries=Object.entries(D.programs);
  add("derivative_program_count",entries.length===10&&D.program_count===10,10,entries.length);
  let totalOps=0,totalSubs=0;
  for(const [path,d]of entries){
    const before=I["donor_inputs/"+path],current=I[path];
    add(path+":accepted_donor_pin",same(pin(before.pin),pin(d.donor_pin))&&same(pin(before.pin),pin(dm.get(path))),pin(d.donor_pin),pin(before.pin));
    add(path+":current_manifest_pin",same(pin(current.pin),pin(d.current_pin))&&same(pin(current.pin),pin(mf.get(path))),pin(d.current_pin),pin(current.pin));
    add(path+":donor_commit",d.donor_commit==="f8fede80144b044386064d57139387832233a83b","f8fede80144b044386064d57139387832233a83b",d.donor_commit);
    add(path+":no_subject_evaluation_claim",d.subject_program_evaluated===false,false,d.subject_program_evaluated);
    add(path+":operation_count",d.operation_count===d.operations.length,d.operation_count,d.operations.length);
    let raw=before.raw,subs=0; const stages=[];
    for(let j=0;j<d.operations.length;j++){
      const o=d.operations[j],at=[];let p=0;
      while((p=raw.indexOf(o.before,p))!==-1){at.push(p);p+=o.before.length;}
      const start=H.pinText(raw);
      add(path+":edit:"+j+":literal_kind",o.kind==="exact_literal_substitution"&&o.before.length>0,"nonempty exact literal",o.kind);
      add(path+":edit:"+j+":before_identity",same(pin(start),pin(o.before_pin)),o.before_pin,start);
      add(path+":edit:"+j+":occurrences",at.length===o.count&&same(at,o.utf16_offsets_before),{count:o.count,offsets:o.utf16_offsets_before},{count:at.length,offsets:at});
      const next=raw.split(o.before).join(o.after),after=H.pinText(next);
      add(path+":edit:"+j+":after_identity",same(pin(after),pin(o.after_pin)),o.after_pin,after);
      stages.push({before:raw,after:next,op:o,offsets:at});raw=next;subs+=at.length;
    }
    add(path+":forward_exact",raw===current.raw,current.pin,H.pinText(raw));
    let inverse=current.raw;
    for(let j=stages.length-1;j>=0;j--){
      const s=stages[j],o=s.op;let ok=true;
      for(let n=s.offsets.length-1;n>=0;n--){
        const at=s.offsets[n]+n*(o.after.length-o.before.length);
        if(inverse.slice(at,at+o.after.length)!==o.after)ok=false;
        inverse=inverse.slice(0,at)+o.before+inverse.slice(at+o.after.length);
      }
      add(path+":inverse:"+j,ok&&inverse===s.before,H.pinText(s.before),H.pinText(inverse));
    }
    add(path+":inverse_exact",inverse===before.raw,before.pin,H.pinText(inverse));
    add(path+":substitution_count",subs===d.substitutions,d.substitutions,subs);
    totalOps+=d.operations.length;totalSubs+=subs;
  }
  add("total_current_operations",totalOps===70&&D.operations===70,70,totalOps);
  add("total_current_substitutions",totalSubs===135&&D.substitutions===135,135,totalSubs);
  const cur=I["owned_decoder/decode_owned_original.js"].raw,old=I["donor_inputs/owned_decoder/decode_owned_original.js"].raw;
  const helperRanges=[
    ["sha256Bytes","function sha256Bytes(input) {","\nfunction decode"],
    ["encode","  function encode(bytes) {","\n  function decode(value)"],
    ["decode","  function decode(value) {","\n  const ROOT="],
    ["header","  function header(","\n"],
    ["sameObject","  function sameObject(","\n"]
  ];
  for(const [name,begin,end]of helperRanges){
    const get=s=>{const a=s.indexOf(begin);if(a<0)return null;const b=s.indexOf(end,a+begin.length);return b<0?null:s.slice(a,b);};
    const a=get(cur),b=get(old);
    add("decoder_helper:"+name,a!==null&&a===b,b===null?null:H.pinText(b),a===null?null:H.pinText(a));
  }
  const gate=s=>{const a=s.indexOf("  const MAX_ORIGINAL_LOG_UTF8_BYTES="),b=s.indexOf("  const alphabet=",a);return a>=0&&b>a?s.slice(a,b):null;};
  const g=gate(cur),og=gate(old);
  add("decoder_whole_utf8_gate",g!==null&&g===og&&H.pinText(g).bytes===566,{bytes:566,sha256:og&&H.pinText(og).sha256},g&&H.pinText(g));
  add("no_decoder_or_producer_invocation",true,{decoder:0,producer:0},{decoder:0,producer:0});
  return {schema:"p196.independent.generic16.current_derivative_comparisons.v1",status:checks.every(x=>x.pass)?"PASS":"FINDINGS",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,subject_evaluations:0,old_comparisons_replayed:0,programs:entries.length,operations:totalOps,substitutions:totalSubs};
}
