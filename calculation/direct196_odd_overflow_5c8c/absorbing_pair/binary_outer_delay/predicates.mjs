// Fixed growth order R,P,L,K,J,I,H,G,F,E:1,1,0,0,0,0,1,0,1,0.
// Saved port records only; no outgoing-row evaluator.
export function outerDelayViolation(p) {
  const [R,P,L,K,J,I,H,G,F,E]=p;
  const port=(x,l,h)=>x[0]===l && x[1]===h;
  const eta=H[1], beta=P[1];
  if(eta>1 || beta>1 || !port(L,1,1) || !port(K,1,0) ||
      !port(J,0,0) || !port(I,1,1) || H[0]!==1 ||
      H[2]!==8+eta || !port(G,1,1) || !port(F,1,1) ||
      F[2]!==0 || !port(E,0,0) || P[0]!==0 || P[2]!==8+beta) return false;
  const forcedP=2+eta+9*beta;
  return R[2]>forcedP || forcedP>R[2]+9;
}
export function selectSaved(records) {
  return records.filter(r=>outerDelayViolation(r.ports ?? JSON.parse(r.state)));
}
