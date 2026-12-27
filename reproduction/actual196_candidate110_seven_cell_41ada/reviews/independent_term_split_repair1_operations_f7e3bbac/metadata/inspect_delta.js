function inspectRepair1ProgramDeltas(input, h) {
  const records = [];
  const canonical = v => JSON.stringify(v === null || typeof v !== 'object' ? v : Array.isArray(v) ? v.map(x => JSON.parse(canonical(x))) : Object.fromEntries(Object.keys(v).sort().map(k => [k, JSON.parse(canonical(v[k]))])));
  const check = (id, actual, expected) => { const pass = canonical(actual) === canonical(expected); records.push({id,pass,actual,expected}); return pass; };
  const pin = f => ({bytes:f.pin.bytes,sha256:f.pin.sha256,git_blob:f.pin.git_blob});
  let operations=0, substitutions=0;
  for (const path of input.program_paths) {
    const current=input.files[path], parent=input.files['history/accepted_parent_packet/'+path], d=input.files['derivations/'+path+'.json'].value;
    check('derivative/'+path+'/parent_identity',pin(parent),d.parent);
    check('derivative/'+path+'/current_identity',pin(current),d.current);
    check('derivative/'+path+'/accepted_parent',d.parent_commit,'0013477f5e54f168e3afcb1fa830141d74624da2');
    check('derivative/'+path+'/operation_count',d.operations.length,d.operation_count);
    let text=parent.raw;const inverse=[];
    for(let i=0;i<d.operations.length;i++){
      const op=d.operations[i], offsets=[];
      for(let at=0;;){const found=text.indexOf(op.old,at);if(found<0)break;offsets.push(found);at=found+op.old.length;}
      check('derivative/'+path+'/operation_'+i+'/occurrences',offsets.length,op.occurrences);
      if(!op.old||offsets.length!==op.occurrences)throw Error('Invalid exact derivative operation '+path+'/'+i);
      const shifted=offsets.map((at,j)=>at+j*(op.new.length-op.old.length));
      text=text.split(op.old).join(op.new);inverse.push({old:op.old,new:op.new,offsets:shifted});operations++;substitutions+=offsets.length;
    }
    check('derivative/'+path+'/forward_exact',text===current.raw,true);
    check('derivative/'+path+'/substitution_count',d.operations.reduce((s,x)=>s+x.occurrences,0),d.substitutions);
    let reversed=current.raw;
    for(const op of inverse.slice().reverse())for(const at of op.offsets.slice().reverse()){
      if(reversed.slice(at,at+op.new.length)!==op.new)throw Error('Inverse source span mismatch '+path);
      reversed=reversed.slice(0,at)+op.old+reversed.slice(at+op.new.length);
    }
    check('derivative/'+path+'/positional_inverse_exact',reversed===parent.raw,true);
  }
  check('derivative/total_programs',input.program_paths.length,8);
  check('derivative/total_operations',operations,62);
  check('derivative/total_substitutions',substitutions,83);
  const blocks=input.files['derivations/unchanged_top_level_blocks.json'].value.blocks;
  check('unchanged_blocks/count',blocks.length,32);
  for(const b of blocks){
    const raw=input.files[b.path].raw.slice(b.current_offset,b.current_offset+b.bytes);
    check('unchanged_blocks/'+b.path+'/'+b.name+'/current_pin',h.pinText(raw),b.current);
    check('unchanged_blocks/'+b.path+'/'+b.name+'/in_accepted_parent',input.files['history/accepted_parent_packet/'+b.path].raw.includes(raw),true);
  }
  const dec=input.files['decoder/decode_owned_original.js'].raw, old=input.files['history/accepted_parent_packet/decoder/decode_owned_original.js'].raw;
  const helpers=input.files['derivations/decoder_byte_helpers.json'].value.helpers;
  check('decoder/helpers/count',helpers.length,5);
  for(const b of helpers){
    const raw=dec.slice(b.start,b.start+b.bytes);
    check('decoder/helpers/'+b.name+'/current_pin',h.pinText(raw),b.current);
    check('decoder/helpers/'+b.name+'/in_accepted_parent',old.includes(raw),true);
  }
  const gate=dec.slice(dec.indexOf('  const MAX_ORIGINAL_LOG_UTF8_BYTES='),dec.indexOf("  const alphabet="));
  const oldGate=old.slice(old.indexOf('  const MAX_ORIGINAL_LOG_UTF8_BYTES='),old.indexOf("  const alphabet="));
  check('decoder/whole_UTF8_gate_exact',gate,oldGate);
  check('decoder/whole_UTF8_gate_bytes',h.pinText(gate).bytes,566);
  check('decoder/whole_UTF8_gate_pin',h.pinText(gate).sha256,input.files['reference/accepted_donor_decoder_review.json'].value.whole_UTF8_gate_sha256);
  const parentOps=input.files['reference/accepted_donor_operations_review.json'].value;
  const parentDecoder=input.files['reference/accepted_donor_decoder_review.json'].value;
  check('adopted/operations_subject',parentOps.reviewed_commit,'0013477f5e54f168e3afcb1fa830141d74624da2');
  check('adopted/operations_status',parentOps.status,'PASS_CANDIDATE110_SEVEN_CELL_OBSTRUCTION_HOSTED_FIRST_COMPILE_PACKET');
  check('adopted/decoder_subject',parentDecoder.reviewed_commit,parentOps.reviewed_commit);
  check('adopted/decoder_source',parentDecoder.decoder_sha256,input.files['history/accepted_parent_packet/decoder/decode_owned_original.js'].pin.sha256);
  check('adopted/producer_source',parentDecoder.producer_sha256,input.files['history/accepted_parent_packet/print_retained_diagnostics.py'].pin.sha256);
  return {schema:'p196.independent.seven_cell.repair1.program_delta_checks.v1',records,passed:records.filter(x=>x.pass).length,failed:records.filter(x=>!x.pass).length,programs:8,operations,substitutions,old_checks_replayed:0,subject_evaluations:0};
}
