function makeRolling32TupleSlots(states) {
  const centers=11;
  if (!Number.isSafeInteger(states) || states<=0) throw Error("Exact positive state capacity required");
  function make(state,centerSlot) {
    if (!Number.isSafeInteger(state) || state<0 || state>=states ||
        !Number.isSafeInteger(centerSlot) || centerSlot<0 || centerSlot>=centers) throw Error("Invalid slot component");
    return String(state)+","+String(centerSlot);
  }
  function read(key) {
    if (typeof key!=="string") throw Error("Tuple slot key must be text");
    const pieces=key.split(",");
    if(pieces.length!==2)throw Error("Two slot components required");
    const state=Number(pieces[0]),centerSlot=Number(pieces[1]);
    if(make(state,centerSlot)!==key)throw Error("Noncanonical tuple slot key");
    return {state,centerSlot};
  }
  function compare(a,b) {
    const x=read(a),y=read(b);
    return x.state<y.state?-1:x.state>y.state?1:x.centerSlot<y.centerSlot?-1:x.centerSlot>y.centerSlot?1:0;
  }
  return Object.freeze({schema:"p196.state_center_tuple_codec.v1",states,centers,make,read,compare});
}
