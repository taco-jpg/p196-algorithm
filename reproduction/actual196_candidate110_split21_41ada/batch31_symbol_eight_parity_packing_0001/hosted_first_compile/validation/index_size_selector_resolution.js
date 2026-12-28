return function(s,H){
 const raw=s.files["restore_inputs.py"].raw,decl=raw.match(/^CHECKOUT_INDEX_BYTES = ([0-9]+)$/m);
 const checks=[
  {id:"index_size_constant_exact",pass:!!decl&&Number(decl[1])===s.files["checkout_payload_index.json"].pin.bytes,actual:decl?Number(decl[1]):null,expected:s.files["checkout_payload_index.json"].pin.bytes},
  {id:"index_size_passed_to_checked_reader",pass:raw.includes("CHECKOUT_INDEX_SHA, CHECKOUT_INDEX_BYTES)")},
  {id:"checked_reader_enforces_size",pass:/def checked\(path, pin, size=None\):[\s\S]{0,600}(size is None|size is not None)/.test(raw)}
 ];
 return {schema:"p196.packing8116.metadata_selector_resolution.v1",classification:"AUTHOR_CHECKER_SELECTOR_ONLY",initial_failed_id:"operative/restore_inputs.py/current_discriminator_3",initial_literal:"== 5214",actual_binding:"CHECKOUT_INDEX_BYTES = 5214; passed as checked(..., CHECKOUT_INDEX_SHA, CHECKOUT_INDEX_BYTES)",programs_changed:false,prior704_passes_adopted_without_replay:true,checks,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,subject_calls:0};
};