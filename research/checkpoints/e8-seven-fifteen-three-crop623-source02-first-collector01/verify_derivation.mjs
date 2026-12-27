export function verifyExactCollectorPair(input, textPin) {
  const checks = [];
  const same = (a,b) => JSON.stringify(a) === JSON.stringify(b);
  const check = (label,pass,evidence) => { checks.push({label,pass:!!pass,evidence}); if(!pass) throw Error(label); };
  for (const key of ["publisher","workflow"]) {
    const d = input.inverse[key], before = input["baseline_"+key], current = input[key];
    check(key+": initial complete pin", same(textPin(before),d.baseline), d.baseline);
    let s = before;
    for (let i=0;i<d.edits.length;i++) {
      const e=d.edits[i];
      check(key+": group "+i+" before pin",same(textPin(s),e.before),e.before);
      check(key+": group "+i+" occurrence count",s.split(e.old).length-1===e.occurrences,{label:e.label,count:e.occurrences});
      check(key+": group "+i+" before regions",e.regions.every(r=>s.slice(r.before_start_utf16,r.before_end_utf16)===e.old),e.label);
      s=s.split(e.old).join(e.new);
      check(key+": group "+i+" after pin",same(textPin(s),e.after),e.after);
      check(key+": group "+i+" after regions",e.regions.every(r=>s.slice(r.after_start_utf16,r.after_end_utf16)===e.new),e.label);
    }
    check(key+": forward complete bytes",s===current,d.current);
    check(key+": complete selected pin",same(textPin(current),d.current),d.current);
    for(let i=d.edits.length-1;i>=0;i--) {
      const e=d.edits[i];
      check(key+": reverse group "+i+" input pin",same(textPin(s),e.after),e.after);
      for(const r of [...e.regions].reverse()) {
        check(key+": reverse exact region "+i+":"+r.after_start_utf16,s.slice(r.after_start_utf16,r.after_end_utf16)===e.new,e.label);
        s=s.slice(0,r.after_start_utf16)+e.old+s.slice(r.after_end_utf16);
      }
      check(key+": reverse group "+i+" output pin",same(textPin(s),e.before),e.before);
    }
    check(key+": inverse complete bytes",s===before,d.baseline);
    check(key+": group and region totals",d.edits.length===d.group_count&&d.edits.reduce((n,e)=>n+e.regions.length,0)===d.region_count,{groups:d.group_count,regions:d.region_count});
  }
  for (const r of input.api.top_level_declarations) {
    check("current complete declaration "+r.name,input.publisher.slice(r.offset_utf16,r.end_utf16)===r.text&&same(textPin(r.text),r.pin),{offset:r.offset_utf16,end:r.end_utf16,pin:r.pin});
    const b=input.baseline_publisher.slice(r.baseline.offset_utf16,r.baseline.end_utf16);
    check("baseline complete declaration "+r.name,same(textPin(b),r.baseline.pin),r.baseline);
    check("whole body equality flag "+r.name,(b===r.text)===r.complete_body_unchanged,r.complete_body_unchanged);
  }
  for (const r of input.api.preserved_nested_declarations) {
    const b=input.baseline_publisher.slice(r.executed_baseline.offset_utf16,r.executed_baseline.end_utf16);
    const c=input.publisher.slice(r.current.offset_utf16,r.current.end_utf16);
    check("nested complete source "+r.name,c===r.current.text&&c===b&&same(textPin(c),r.current.pin)&&same(r.current.pin,r.executed_baseline.pin),{current:r.current.pin,baseline:r.executed_baseline.pin});
  }
  check("eight unchanged generic declarations",input.api.top_level_declarations.filter(r=>r.complete_body_unchanged).length===8,8);
  check("two unchanged nested declarations",input.api.preserved_nested_declarations.length===2,2);
  const ar=input.api.preserved_archive_loop;
  check("whole archive processing exact",input.publisher.slice(ar.current.offset_utf16,ar.current.end_utf16)===ar.current.text&&input.baseline_publisher.slice(ar.executed_baseline.offset_utf16,ar.executed_baseline.end_utf16)===ar.current.text&&same(textPin(ar.current.text),ar.current.pin),ar.current.pin);
  check("entrypoint unchanged",input.publisher.slice(input.api.entrypoint.offset_utf16)===input.api.entrypoint.text&&input.baseline_publisher.endsWith(input.api.entrypoint.text),input.api.entrypoint);
  const w=input.workflow, p=input.publisher, pin=textPin(p);
  check("current workflow byte guard",w.includes("p.stat().st_size == "+pin.bytes),pin.bytes);
  check("current workflow digest guard",w.includes("== '"+pin.sha256+"'"),pin.sha256);
  check("exact publisher path selected",w.includes("/"+input.control_path+"\n")&&w.includes("pathlib.Path('"+input.control_path+"')"),input.control_path);
  check("exact branch and workflow source constants",p.includes('BRANCH = "'+input.branch+'"')&&p.includes('WORKFLOW = "'+input.workflow_path+'"'),{branch:input.branch,workflow:input.workflow_path});
  return {schema:"p196.exact-collector-derivation-reproduction.v1",status:"PASS",check_count:checks.length,checks};
}
