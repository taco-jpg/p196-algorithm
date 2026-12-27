function invokeFrozenNineAlias398Once(raw, checkpoint) {
  const previous = JSON.parse(raw.previous);
  const diagnosis = JSON.parse(raw.diagnosis);
  const acceptedCollision = JSON.parse(raw.acceptedCollision);
  checkpoint({phase:"ARGUMENTS_PARSED",tuple_factory_invocations:0,constructor_invocations:0,search_invocations:0});
  const makeSlots = new Function(raw.tupleSlots_factory + "\nreturn makeRolling32TupleSlots;")();
  checkpoint({phase:"TUPLE_FACTORY_ENTERED",tuple_factory_invocations:1,constructor_invocations:0,search_invocations:0});
  const tupleSlots = makeSlots(1198062178275840);
  const construct = new Function(raw.constructor + "\nreturn constructNineAlias398Candidate;")();
  checkpoint({phase:"CONSTRUCTOR_ENTERED",tuple_factory_invocations:1,constructor_invocations:1,search_invocations:0});
  const output = construct(previous, diagnosis, tupleSlots, acceptedCollision);
  checkpoint({phase:"CONSTRUCTOR_RETURNED",tuple_factory_invocations:1,constructor_invocations:1,search_invocations:0});
  return JSON.stringify(output, null, 2) + "\n";
}
