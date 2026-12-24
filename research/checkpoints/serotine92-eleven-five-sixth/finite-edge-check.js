// Only the two new finite edge implications; original producer is not called.
export function checkNewElevenFiveEdges() {
  const low = s => Math.floor(s / 2), high = s => s % 2;
  const first = p => p % 4, second = p => Math.floor(p / 4);
  const out = (x,p,q) => (x + low(p)) % 10 + (x + high(q)) % 10;
  const edge = (x,p,q) => {
    const a=first(p), b=first(q), c=second(p), d=second(q);
    const y=out(x,a,b), z=out(y,c,d);
    return Math.floor((x+low(a))/10)===low(b) &&
      Math.floor((x+high(b))/10)===high(a) &&
      Math.floor((y+low(c))/10)===low(d) &&
      Math.floor((y+high(d))/10)===high(c) && z<=9;
  };
  return {
    status:"COMPUTATIONAL_ONLY",
    scope:"Two new finite edge implications only; no old fifth/sixth enumeration",
    successors15from7:Array.from({length:16},(_,q)=>q).filter(q=>edge(15,7,q)),
    blocked17:[10,11,14,15].map(p=>({
      state:p,
      outgoing17:Array.from({length:16},(_,q)=>q).some(q=>edge(17,p,q))
    })),
    lean_correspondence:["fifteen_boundary","seventeen_blocked"]
  };
}
