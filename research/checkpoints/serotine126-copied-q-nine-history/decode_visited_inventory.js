function decodeVisitedInventory(record) {
  let previous=""; const states=[];
  for(const [prefixLength,suffix] of record.frontcoded_states){
    if(!Number.isInteger(prefixLength)||prefixLength<0||prefixLength>previous.length)throw Error("Bad prefix length");
    previous=previous.slice(0,prefixLength)+suffix;states.push(previous);
  }
  if(states.length!==record.state_count)throw Error("State count mismatch");
  return states;
}
