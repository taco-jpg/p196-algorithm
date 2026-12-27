function constructLengthFive398Candidate(previous, diagnosis, tupleSlots) {
  const OLD = 1198062178275840, N = 5990310891379200, K = 11;
  if (previous?.schema !== "p196.nine_alias_prefix398_candidate.v1" ||
      previous.states !== OLD || previous.initial !== 0 ||
      diagnosis?.schema !== "p196.current398.batch9.saved_literal_diagnosis.v1" ||
      diagnosis.alias_links?.length !== 6 || diagnosis.batch !== 9)
    throw Error("Exact current398 candidate and saved six-alias diagnosis required");
  if (tupleSlots?.schema !== "p196.state_center_tuple_codec.v1" ||
      tupleSlots.states !== N || tupleSlots.centers !== K)
    throw Error("Exact new state-center tuple codec required");
  const OLD_SLOTS = (BigInt(OLD) * 11n).toString(), NEW_SLOTS = (BigInt(N) * 11n).toString();
  if (previous.slotCountDecimal !== OLD_SLOTS || diagnosis.new_slot_count_decimal !== NEW_SLOTS)
    throw Error("Exact decimal slot capacities required");
  const checked = q => {
    if (!Number.isSafeInteger(q) || q < 0 || q >= OLD) throw Error("Invalid saved old coordinate");
    return q;
  };
  let projections = 0;
  const lift = (q, w) => {
    checked(q);
    if (!Array.isArray(w.pairs) || !w.pairs.every(a => Number.isInteger(a) && a >= 0 && a < 19))
      throw Error("Saved word labels required");
    const r = w.pairs.length % 5, v = 5 * q + r;
    if (!Number.isSafeInteger(v) || v < 0 || v >= N || Math.floor(v / 5) !== q || v % 5 !== r)
      throw Error("New exact projection mismatch");
    projections++;
    return v;
  };
  const accepted = JSON.parse(JSON.stringify(previous.accepted));
  if (accepted.schema !== "p196.retained_certificate.tuple_coordinate_analysis.v1" ||
      accepted.existing_frontier_batches !== 0 || accepted.current_forced_negative.length !== 0)
    throw Error("Fresh accepted current coordinate table required");
  const transport = row => {
    const oldState = row.state, state = lift(oldState, row.word);
    const expectedSlot = row.word.center === null ? 0 : row.word.center / 2 + 1;
    if (row.terminalSlot !== expectedSlot || row.slotKey !== oldState + "," + row.terminalSlot)
      throw Error("Saved center-slot coordinate mismatch");
    return {...row, historical_nine398:{state:oldState,slot:row.slot,slotKey:row.slotKey},
      state, lengthResidue5:row.word.pairs.length % 5,
      slot:{state,centerSlot:row.terminalSlot}, slotKey:tupleSlots.make(state,row.terminalSlot),
      coordinate_derivation:"Exact saved-state product with length modulo5; no old DFA word or physical run"};
  };
  accepted.positives = accepted.positives.map(transport);
  accepted.negatives = accepted.negatives.map(transport);
  const preserved = previous.observedAliasFamily.map(a => {
    const acceptedState=lift(a.acceptedState,a.acceptedWord), inputState=lift(a.inputState,a.physicalInput);
    const separated=acceptedState!==inputState;
    if(a.separated && !separated)throw Error("An inherited state distinction was lost");
    return {...a,historical_nine398:{acceptedState:a.acceptedState,inputState:a.inputState},
      acceptedState,inputState,separated,lengthFive:[a.acceptedWord.pairs.length%5,a.physicalInput.pairs.length%5]};
  });
  const current = diagnosis.alias_links.map(a => {
    const acceptedState=lift(a.commonState,a.acceptedWord), inputState=lift(a.commonState,a.physicalInput);
    const separated=acceptedState!==inputState;
    if(!separated)throw Error("A current saved alias remains merged");
    return {...a,acceptedState,inputState,separated,
      lengthFive:[a.acceptedWord.pairs.length%5,a.physicalInput.pairs.length%5]};
  });
  const positiveSlots=new Set(accepted.positives.map(r=>r.slotKey));
  const conflicts=accepted.negatives.filter(r=>positiveSlots.has(r.slotKey)).map(r=>r.slotKey);
  if(conflicts.length)throw Error("Retained positive-negative coordinate conflict");
  return {
    schema:"p196.length_five398_candidate.v1",
    status:"EXACT_SAVED_COORDINATE_PRODUCT_CONSTRUCTED_UNCOMPILED",
    states:N,slotCountDecimal:NEW_SLOTS,initial:0,extraLengthModulus:5,
    inheritedStateCapacity:OLD,
    inheritedFocusedCapacity:previous.inheritedFocusedCapacity,
    inheritedRegisterCapacity:previous.inheritedRegisterCapacity,
    inheritedTrieCapacity:previous.inheritedTrieCapacity,
    prefixRegisterStates:398,suffixRegisterStates:32,inheritedLengthModulus:3,
    rules:{packing:"5 * old398State + lengthMod5",projection:"floor(newState / 5)",
      clock_step:"(lengthMod5 + 1) % 5",retained:"Every old398 coordinate including lengthMod3"},
    accepted,observedAliasFamily:[...preserved,...current],positiveNegativeConflicts:conflicts,
    inherited_inactive_pending_evidence:previous.inactive_pending_evidence,
    inactive_pending_evidence:{negative_tail:diagnosis.new_negative_tail,
      reason:"New finite tail is not promoted into accepted negative rows before actual compiled acceptance"},
    encoding:{individual_state_safe:true,individual_slot_Number_safe:false,
      slot_keys:"state,centerSlot",product_keys:"physical,inputState,outputState",numeric_pair_packing:false},
    counters:{retained_obligation_rows:accepted.positives.length+accepted.negatives.length,
      transported_obligation_rows:accepted.positives.length+accepted.negatives.length,
      inherited_alias_pairs:preserved.length,current_alias_pairs:current.length,
      projection_checks:projections,newly_accepted_negative_heads:0,
      physical_evaluations:0,old_DFA_word_runs:0,old_product_replays:0,old_proof_replays:0},
    Lean_status:"UNCOMPILED_SPECIALIZATION_GENERIC_FIRST_COMPILE_PENDING",
    numeric_base_to_typed_DFA_correspondence:"PENDING_INHERITED_BRIDGE",
    full_kernel_acceptance:false,P196:"UNRESOLVED"
  };
}
