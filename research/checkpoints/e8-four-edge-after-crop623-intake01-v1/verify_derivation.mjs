// Pure static reproduction: no compiler, network, artifact, filesystem or ref action.
export function verifyDerivation(inputs, textPin) {
  const checks = [];
  const need = (id, pass) => { checks.push({ id, pass: !!pass }); if (!pass) throw new Error(id); };
  const same = (a,b) => JSON.stringify(a) === JSON.stringify(b);
  const inv = JSON.parse(inputs.inverse);
  for (const key of ["wrapper","workflow","assembler"]) {
    const record = inv[key], old = inputs[key + "_old"], current = inputs[key];
    need(key + ".old_pin", same(textPin(old),record.old));
    need(key + ".current_pin", same(textPin(current),record.current));
    let out = old;
    for (const group of record.groups) {
      need(key + ".group_before_pin." + group.index, same(textPin(out),group.before_pin));
      const found=[]; let at=0;
      while ((at=out.indexOf(group.before,at))>=0) { found.push(at); at+=group.before.length; }
      need(key + ".group_positions." + group.index, same(found,group.positions_before_utf16) && found.length===group.count);
      for (const position of [...found].reverse()) out=out.slice(0,position)+group.after+out.slice(position+group.before.length);
      need(key + ".group_after_pin." + group.index, same(textPin(out),group.after_pin));
    }
    need(key + ".forward_whole", out===current);
    for (const group of [...record.groups].reverse()) for (const position of [...group.positions_after_utf16].reverse()) {
      need(key + ".inverse_slice." + group.index + "." + position,out.slice(position,position+group.after.length)===group.after);
      out=out.slice(0,position)+group.before+out.slice(position+group.after.length);
    }
    need(key + ".inverse_whole",out===old);
  }
  for (const key of ["outer","result_plan"]) {
    const record=inv.json[key],oldText=inputs[key+"_old"],currentText=inputs[key];
    need(key+".old_pin",same(textPin(oldText),record.old));
    need(key+".current_pin",same(textPin(currentText),record.current));
    const old=JSON.parse(oldText),out=JSON.parse(currentText);
    for(const group of [...record.changes].reverse()) {
      const name=group.pointer.slice(1); if(group.old_present)out[name]=group.before;else delete out[name];
    }
    const restored=Object.fromEntries(Object.keys(old).map(name=>[name,out[name]]));
    need(key+".inverse_whole",JSON.stringify(restored,null,2)+"\n"===oldText);
  }
  const plan=JSON.parse(inputs.result_plan),transport=JSON.parse(inputs.original_transport),root=JSON.parse(inputs.acceptance);
  need("result.exact_original_transport",same(plan.transport_artifact,transport));
  need("result.one_target",transport.accepted_target_order.length===1&&transport.accepted_target_order[0]===root.module);
  need("result.exact_root_triple",same(transport.accepted_targets[root.module],{source_sha256:root.source.sha256,object_sha256:root.object.sha256,receipt_sha256:root.target_receipt.sha256}));
  need("result.only_one_addition",transport.baseline_pair_count===623&&transport.accepted_pair_count===624);
  return {status:"PASS_STATIC_TEXT_AND_SCOPE_REPRODUCTION",checks,check_count:checks.length,metadata_runtime_executed:false};
}
