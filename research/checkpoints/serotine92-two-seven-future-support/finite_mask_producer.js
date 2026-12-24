function fourthMaskSupport() {
  const outgoingAtFive = [9,14,15,16,17];
  const records=[];
  for(let w=0;w<19;w++)for(let c=0;c<2;c++){
    const emitted=(w+Math.floor(8/10))%10+(7+Math.floor((w+c)/10))%10;
    records.push({q3:w,actualHighBounded:c,emitted,
      accepted:outgoingAtFive.includes(emitted)});
  }
  return {
    status:"COMPUTATIONAL_CHECK_ONLY",
    source:"Accepted Basic.outgoingB at state5",
    records,
    exactSupport:[...new Set(records.filter(r=>r.accepted).map(r=>r.q3))],
    oneTwoBlocked:[1,2].every(s=>!outgoingAtFive.includes(s)),
    scope:"Only38 scalar mask substitutions; no inverse or whole-word census."
  };
}
